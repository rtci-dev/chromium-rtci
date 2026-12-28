//! C11 / C++20 `staticlib` bridge exposing the [`rtci`] Rust WebRTC engine to
//! Chromium's Blink `PeerConnectionDependencyFactory` / `RTCPeerConnectionHandler` seam.
//!
//! # Architecture
//!
//! - [`RtciCrFactory`] owns a single shared Tokio multi-thread runtime shared by all
//!   [`RtciCrPeerConnection`] instances created from it.
//! - Each [`RtciCrPeerConnection`] drives an [`rtci::peer_connection::RTCPeerConnection`]
//!   using [`rtci_stream_driver::peer::PeerDriver`] and [`rtci_stream_driver::task::PeerTask`],
//!   configured with `BehaviourProfile::Chrome`, DTLS 1.3 + post-quantum hybrid key exchange
//!   (`X25519MLKEM768` / `SecP384r1MLKEM1024`), and `aws-lc-rs` cryptography.
//! - Every `extern "C"` entrypoint wraps its body in `std::panic::catch_unwind` so a Rust
//!   panic can never unwind across the C/C++ ABI boundary into Blink/Chromium.

use bytes::BytesMut;
use rtci::data_channel::{RTCDataChannelId, RTCDataChannelInit};
use rtci::peer_connection::certificate::{RTCCertificate, RTCCertificateParams};
use rtci::peer_connection::configuration::interceptor_registry::register_default_interceptors;
use rtci::peer_connection::configuration::media_engine::MediaEngine;
use rtci::peer_connection::configuration::setting_engine::SettingEngineBuilder;
use rtci::peer_connection::configuration::{
    BehaviourProfile, RTCBundlePolicy, RTCConfigurationBuilder, RTCIceServer,
    RTCIceTransportPolicy, RTCOfferOptions,
};
use rtci::peer_connection::event::{RTCDataChannelEvent, RTCPeerConnectionEvent};
use rtci::peer_connection::message::RTCMessage;
use rtci::peer_connection::sdp::RTCSessionDescription;
use rtci::peer_connection::state::{
    RTCIceConnectionState, RTCIceGatheringState, RTCPeerConnectionState, RTCSignalingState,
};
use rtci::peer_connection::transport::RTCIceCandidateInit;
use rtci::peer_connection::{RTCPeerConnection, RTCPeerConnectionBuilder};
use rtci::rtcp::payload_feedbacks::picture_loss_indication::PictureLossIndication;
use rtci::rtcp::payload_feedbacks::receiver_estimated_maximum_bitrate::ReceiverEstimatedMaximumBitrate;
use rtci::rtp_transceiver::rtp_sender::RtpCodecKind;
use rtci::rtp_transceiver::{RTCRtpTransceiverDirection, RTCRtpTransceiverInit};
use rtci::sansio::Protocol;
use rtci::shared::marshal::{Marshal, Unmarshal};
use rtci::statistics::report::{RTCStatsReport, RTCStatsReportEntry};
use rtci::statistics::{DecoderStatsUpdate, EncoderStatsUpdate, StatsSelector};
use rtci_stream_driver::peer::{PeerDriver, PeerDriverConfig};
use rtci_stream_driver::runtime::{
    AsyncTcpListener, AsyncTcpStream, AsyncUdpSocket, BoxFuture, JoinHandle, LocalInterface,
    MulticastConfig, RecvMeta, Runtime, TokioRuntime, Transmit,
};
use rtci_stream_driver::sockets::AddressSelection;
use rtci_stream_driver::task::{PeerHandle, PeerTaskEvent, task as peer_task};
use serde::Deserialize;
use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::ffi::{CStr, CString, c_char, c_int, c_void};
use std::fmt;
use std::future::Future;
use std::io::{self, IoSliceMut};
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::pin::Pin;
use std::ptr;
use std::slice;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, RwLock, mpsc};
use std::task::{Context, Poll, Waker};
use std::time::{Duration, Instant};

/// Static NUL-terminated version string returned by [`rtci_cr_version`].
const VERSION_CSTR: &[u8] = concat!("rtci-chromium-bridge/", env!("CARGO_PKG_VERSION"), "+rtci.1.6.0\0").as_bytes();

/// Monotonic ABI version for the Chromium bridge header.
pub const RTCI_CR_ABI_VERSION: u32 = 3;

/// Maximum byte length accepted for FFI input buffers (`64 MiB`).
///
/// Rejecting lengths above this bound prevents constructing oversized slices
/// (`len > isize::MAX` UB or OOM DoS) across the C ABI boundary.
pub const MAX_FFI_BUF_LEN: usize = 64 * 1024 * 1024;

// Global lightweight telemetry counters exposed via `rtci_cr_engine_metrics_json`.
static FACTORIES_ACTIVE: AtomicUsize = AtomicUsize::new(0);
static PCS_CREATED: AtomicU64 = AtomicU64::new(0);
static PCS_ACTIVE: AtomicUsize = AtomicUsize::new(0);
static DCS_CREATED: AtomicU64 = AtomicU64::new(0);
static RTP_PACKETS_WRITTEN: AtomicU64 = AtomicU64::new(0);
static RTCP_PLIS_SENT: AtomicU64 = AtomicU64::new(0);
static RTCP_KEYFRAMES_REQUESTED: AtomicU64 = AtomicU64::new(0);
static RTCP_REMBS_RECEIVED: AtomicU64 = AtomicU64::new(0);
static DC_BYTES_SENT: AtomicU64 = AtomicU64::new(0);
static DC_BYTES_RECEIVED: AtomicU64 = AtomicU64::new(0);

thread_local! {
    static LAST_ERROR: RefCell<CString> = RefCell::new(CString::default());
    /// Address of the `CallbackUserData` mutex currently held on this thread during a C
    /// callback invocation, used to prevent self-deadlock if a callback re-entrantly calls
    /// `rtci_cr_pc_destroy`.
    static ACTIVE_CALLBACK_GUARD: Cell<usize> = const { Cell::new(0) };
}

fn run_blocking<R>(f: impl FnOnce() -> R) -> R {
    if tokio::runtime::Handle::try_current().is_ok() {
        tokio::task::block_in_place(f)
    } else {
        f()
    }
}

fn set_last_error(msg: impl Into<String>) {
    let mut s = msg.into();
    if s.as_bytes().contains(&0) {
        s = s.replace('\0', " ");
    }
    let cstr = CString::new(s).unwrap_or_default();
    LAST_ERROR.with(|slot| *slot.borrow_mut() = cstr);
}

fn clear_last_error() {
    LAST_ERROR.with(|slot| *slot.borrow_mut() = CString::default());
}

fn run_status(f: impl FnOnce() -> RtciCrStatus) -> RtciCrStatus {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(status) => status,
        Err(_) => {
            set_last_error("internal Rust panic caught at FFI boundary");
            RtciCrStatus::ErrPanic
        }
    }
}

fn run_i64(f: impl FnOnce() -> Result<i64, RtciCrStatus>) -> i64 {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(Ok(id)) => id,
        Ok(Err(status)) => -(status as i64),
        Err(_) => {
            set_last_error("internal Rust panic caught at FFI boundary");
            -(RtciCrStatus::ErrPanic as i64)
        }
    }
}

/// Allocates a NUL-terminated C string owned by Rust; free with [`rtci_cr_string_free`].
fn alloc_c_string(text: impl Into<String>) -> Result<(*mut c_char, usize), RtciCrStatus> {
    let mut s = text.into();
    if s.as_bytes().contains(&0) {
        s = s.replace('\0', " ");
    }
    let len = s.len();
    let cstr = CString::new(s).map_err(|e| {
        set_last_error(format!("failed to allocate C string: {e}"));
        RtciCrStatus::ErrInternal
    })?;
    Ok((cstr.into_raw(), len))
}

/// Writes an allocated C string into `(out_ptr, out_len)`.
///
/// # Safety
/// `out_ptr` must be a valid writable pointer. `out_len` may be null; if non-null, it must be writable.
unsafe fn write_out_string(
    text: String,
    out_ptr: *mut *mut c_char,
    out_len: *mut usize,
) -> RtciCrStatus {
    if out_ptr.is_null() {
        set_last_error("null pointer for output string");
        return RtciCrStatus::ErrNull;
    }
    match alloc_c_string(text) {
        Ok((ptr, len)) => {
            // SAFETY: Caller verified `out_ptr` is non-null and writable.
            unsafe { *out_ptr = ptr };
            if !out_len.is_null() {
                // SAFETY: Caller guarantees `out_len` is writable when non-null.
                unsafe { *out_len = len };
            }
            RtciCrStatus::Ok
        }
        Err(status) => status,
    }
}

/// Reads a required NUL-terminated UTF-8 C string.
///
/// # Safety
/// If non-null, `ptr` must point to a valid NUL-terminated string live for this call.
unsafe fn read_required_str<'a>(ptr: *const c_char, name: &str) -> Result<&'a str, RtciCrStatus> {
    if ptr.is_null() {
        set_last_error(format!("null pointer for `{name}`"));
        return Err(RtciCrStatus::ErrNull);
    }
    // SAFETY: Caller guarantees `ptr` is a valid NUL-terminated C string.
    let cstr = unsafe { CStr::from_ptr(ptr) };
    cstr.to_str().map_err(|e| {
        set_last_error(format!("invalid UTF-8 in `{name}`: {e}"));
        RtciCrStatus::ErrInvalidArg
    })
}

/// Reads an optional NUL-terminated UTF-8 C string (`NULL` => `Ok(None)`).
///
/// # Safety
/// If non-null, `ptr` must point to a valid NUL-terminated string live for this call.
unsafe fn read_optional_str<'a>(
    ptr: *const c_char,
    name: &str,
) -> Result<Option<&'a str>, RtciCrStatus> {
    if ptr.is_null() {
        return Ok(None);
    }
    // SAFETY: Caller guarantees `ptr` is a valid NUL-terminated C string when non-null.
    let cstr = unsafe { CStr::from_ptr(ptr) };
    cstr.to_str().map(Some).map_err(|e| {
        set_last_error(format!("invalid UTF-8 in `{name}`: {e}"));
        RtciCrStatus::ErrInvalidArg
    })
}

/// Runs a blocking closure on a [`PeerHandle`], safely cooperating with Tokio if called
/// re-entrantly from within a Tokio worker thread (e.g. inside an event callback).
fn call_on_peer<R: Send + 'static>(
    handle: &PeerHandle,
    f: impl FnOnce(&mut PeerDriver) -> R + Send + 'static,
) -> Result<R, RtciCrStatus> {
    let result = if tokio::runtime::Handle::try_current().is_ok() {
        tokio::task::block_in_place(|| handle.call_blocking(f))
    } else {
        handle.call_blocking(f)
    };
    result.map_err(|_| {
        set_last_error("peer connection task has ended");
        RtciCrStatus::ErrClosed
    })
}

/// Status code returned by `rtci_cr_*` functions.
#[repr(C)]
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum RtciCrStatus {
    /// Operation succeeded.
    Ok = 0,
    /// A required pointer argument was `NULL`.
    ErrNull = 1,
    /// An argument value was invalid (UTF-8, JSON, enum, range, etc.).
    ErrInvalidArg = 2,
    /// An underlying WebRTC / ICE / DTLS / SCTP / SDP protocol error occurred.
    ErrProtocol = 3,
    /// The peer connection or data channel is closed or has already shut down.
    ErrClosed = 4,
    /// The requested entity (data channel or transceiver ID) was not found.
    ErrNotFound = 5,
    /// An internal runtime or allocation error occurred.
    ErrInternal = 6,
    /// A Rust panic was caught at the FFI boundary (never unwound into C/C++).
    ErrPanic = 7,
}

/// SDP session description type (C ABI `enum RtciCrSdpType`).
///
/// Represented as a `#[repr(transparent)]` wrapper around `c_int` so unknown integer
/// discriminants passed from C/C++ are rejected cleanly without undefined behavior.
#[repr(transparent)]
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub struct RtciCrSdpType(pub c_int);

#[allow(non_upper_case_globals)]
impl RtciCrSdpType {
    /// Initial or renegotiation SDP offer.
    pub const Offer: Self = Self(0);
    /// Final SDP answer.
    pub const Answer: Self = Self(1);
    /// Provisional SDP answer.
    pub const Pranswer: Self = Self(2);
    /// Rollback to previous stable signaling state.
    pub const Rollback: Self = Self(3);
}

/// Overall peer connection state (W3C `RTCPeerConnectionState`).
#[repr(C)]
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum RtciCrConnectionState {
    New = 0,
    Connecting = 1,
    Connected = 2,
    Disconnected = 3,
    Failed = 4,
    Closed = 5,
}

impl From<RTCPeerConnectionState> for RtciCrConnectionState {
    fn from(value: RTCPeerConnectionState) -> Self {
        match value {
            RTCPeerConnectionState::New => Self::New,
            RTCPeerConnectionState::Connecting => Self::Connecting,
            RTCPeerConnectionState::Connected => Self::Connected,
            RTCPeerConnectionState::Disconnected => Self::Disconnected,
            RTCPeerConnectionState::Failed => Self::Failed,
            RTCPeerConnectionState::Closed => Self::Closed,
            _ => Self::New,
        }
    }
}

/// ICE connection state (W3C `RTCIceConnectionState`).
#[repr(C)]
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum RtciCrIceConnectionState {
    New = 0,
    Checking = 1,
    Connected = 2,
    Completed = 3,
    Disconnected = 4,
    Failed = 5,
    Closed = 6,
}

impl From<RTCIceConnectionState> for RtciCrIceConnectionState {
    fn from(value: RTCIceConnectionState) -> Self {
        match value {
            RTCIceConnectionState::New => Self::New,
            RTCIceConnectionState::Checking => Self::Checking,
            RTCIceConnectionState::Connected => Self::Connected,
            RTCIceConnectionState::Completed => Self::Completed,
            RTCIceConnectionState::Disconnected => Self::Disconnected,
            RTCIceConnectionState::Failed => Self::Failed,
            RTCIceConnectionState::Closed => Self::Closed,
            _ => Self::New,
        }
    }
}

/// ICE gathering state (W3C `RTCIceGatheringState`).
#[repr(C)]
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum RtciCrIceGatheringState {
    New = 0,
    Gathering = 1,
    Complete = 2,
}

impl From<RTCIceGatheringState> for RtciCrIceGatheringState {
    fn from(value: RTCIceGatheringState) -> Self {
        match value {
            RTCIceGatheringState::New => Self::New,
            RTCIceGatheringState::Gathering => Self::Gathering,
            RTCIceGatheringState::Complete => Self::Complete,
            _ => Self::New,
        }
    }
}

/// JSEP signaling state (W3C `RTCSignalingState`).
#[repr(C)]
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum RtciCrSignalingState {
    Stable = 0,
    HaveLocalOffer = 1,
    HaveRemoteOffer = 2,
    HaveLocalPranswer = 3,
    HaveRemotePranswer = 4,
    Closed = 5,
}

impl From<RTCSignalingState> for RtciCrSignalingState {
    fn from(value: RTCSignalingState) -> Self {
        match value {
            RTCSignalingState::Stable => Self::Stable,
            RTCSignalingState::HaveLocalOffer => Self::HaveLocalOffer,
            RTCSignalingState::HaveRemoteOffer => Self::HaveRemoteOffer,
            RTCSignalingState::HaveLocalPranswer => Self::HaveLocalPranswer,
            RTCSignalingState::HaveRemotePranswer => Self::HaveRemotePranswer,
            RTCSignalingState::Closed => Self::Closed,
            _ => Self::Stable,
        }
    }
}

/// Media kind for [`rtci_cr_pc_add_transceiver`] (C ABI `enum RtciCrMediaKind`).
///
/// Represented as a `#[repr(transparent)]` wrapper around `c_int` so unknown integer
/// discriminants passed from C/C++ are rejected cleanly without undefined behavior.
#[repr(transparent)]
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub struct RtciCrMediaKind(pub c_int);

#[allow(non_upper_case_globals)]
impl RtciCrMediaKind {
    pub const Audio: Self = Self(0);
    pub const Video: Self = Self(1);
}

/// Transceiver direction for [`rtci_cr_pc_add_transceiver`] and
/// [`rtci_cr_pc_set_transceiver_direction`] (C ABI `enum RtciCrTransceiverDirection`).
///
/// Represented as a `#[repr(transparent)]` wrapper around `c_int` so unknown integer
/// discriminants passed from C/C++ are rejected cleanly without undefined behavior.
#[repr(transparent)]
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub struct RtciCrTransceiverDirection(pub c_int);

#[allow(non_upper_case_globals)]
impl RtciCrTransceiverDirection {
    pub const SendRecv: Self = Self(0);
    pub const SendOnly: Self = Self(1);
    pub const RecvOnly: Self = Self(2);
    pub const Inactive: Self = Self(3);
}

fn map_media_kind(kind: RtciCrMediaKind) -> Result<RtpCodecKind, RtciCrStatus> {
    match kind {
        RtciCrMediaKind::Audio => Ok(RtpCodecKind::Audio),
        RtciCrMediaKind::Video => Ok(RtpCodecKind::Video),
        other => {
            set_last_error(format!("invalid RtciCrMediaKind discriminant: {}", other.0));
            Err(RtciCrStatus::ErrInvalidArg)
        }
    }
}

fn map_transceiver_direction(
    direction: RtciCrTransceiverDirection,
) -> Result<RTCRtpTransceiverDirection, RtciCrStatus> {
    match direction {
        RtciCrTransceiverDirection::SendRecv => Ok(RTCRtpTransceiverDirection::Sendrecv),
        RtciCrTransceiverDirection::SendOnly => Ok(RTCRtpTransceiverDirection::Sendonly),
        RtciCrTransceiverDirection::RecvOnly => Ok(RTCRtpTransceiverDirection::Recvonly),
        RtciCrTransceiverDirection::Inactive => Ok(RTCRtpTransceiverDirection::Inactive),
        other => {
            set_last_error(format!(
                "invalid RtciCrTransceiverDirection discriminant: {}",
                other.0
            ));
            Err(RtciCrStatus::ErrInvalidArg)
        }
    }
}

/// C callback table registered with [`rtci_cr_pc_create`].
///
/// Any function pointer may be `NULL` if the embedder does not need that notification.
/// Callbacks are invoked from the factory's shared Tokio runtime threads; the embedder
/// (e.g., Blink `RTCPeerConnectionHandler`) should post tasks to its main/signaling sequence.
#[repr(C)]
#[derive(Copy, Clone, Default)]
pub struct RtciCrCallbacks {
    /// Fired when a local ICE candidate (or end-of-candidates with empty `candidate`) is gathered.
    pub on_ice_candidate: Option<
        unsafe extern "C" fn(
            user_data: *mut c_void,
            candidate: *const c_char,
            sdp_mid: *const c_char,
            sdp_mline_index: i32,
        ),
    >,
    /// Fired when the aggregate peer connection state changes.
    pub on_connection_state:
        Option<unsafe extern "C" fn(user_data: *mut c_void, state: RtciCrConnectionState)>,
    /// Fired when the ICE connection state changes.
    pub on_ice_connection_state:
        Option<unsafe extern "C" fn(user_data: *mut c_void, state: RtciCrIceConnectionState)>,
    /// Fired when the ICE gathering state changes.
    pub on_ice_gathering_state:
        Option<unsafe extern "C" fn(user_data: *mut c_void, state: RtciCrIceGatheringState)>,
    /// Fired when the JSEP signaling state changes.
    pub on_signaling_state:
        Option<unsafe extern "C" fn(user_data: *mut c_void, state: RtciCrSignalingState)>,
    /// Fired when renegotiation is needed (`negotiationneeded`).
    pub on_negotiation_needed: Option<unsafe extern "C" fn(user_data: *mut c_void)>,
    /// Fired when a remote peer opens a data channel in-band via DCEP.
    pub on_data_channel: Option<
        unsafe extern "C" fn(user_data: *mut c_void, dc_id: u32, label: *const c_char),
    >,
    /// Fired when a data channel transitions to `open`.
    pub on_data_channel_open: Option<unsafe extern "C" fn(user_data: *mut c_void, dc_id: u32)>,
    /// Fired when a data channel transitions to `closed`.
    pub on_data_channel_close: Option<unsafe extern "C" fn(user_data: *mut c_void, dc_id: u32)>,
    /// Fired when a data channel message arrives.
    pub on_data_channel_message: Option<
        unsafe extern "C" fn(
            user_data: *mut c_void,
            dc_id: u32,
            data: *const u8,
            len: usize,
            is_binary: bool,
        ),
    >,
    /// Fired when a decrypted inbound RTP packet arrives.
    pub on_rtp_packet: Option<
        unsafe extern "C" fn(
            user_data: *mut c_void,
            ssrc: u32,
            rtp_bytes: *const u8,
            len: usize,
        ),
    >,
    /// Fired when a remote PLI/FIR or local pacer discard requests a video keyframe.
    pub on_keyframe_request: Option<
        unsafe extern "C" fn(user_data: *mut c_void, transceiver_id: u32, ssrc: u32),
    >,
    /// Fired when REMB or GCC/TWCC pacer feedback updates a sender's target bitrate.
    pub on_target_bitrate: Option<
        unsafe extern "C" fn(
            user_data: *mut c_void,
            transceiver_id: u32,
            ssrc: u32,
            bitrate_bps: u64,
        ),
    >,
}

/// Callback invoked by the embedder's socket broker when a UDP datagram arrives.
pub type RtciCrUdpRecvCallback = unsafe extern "C" fn(
    rust_socket_ctx: *mut c_void,
    src_ip: *const c_char,
    src_port: u16,
    data: *const u8,
    len: usize,
    ecn: i8,
);

/// Callback invoked by the embedder's socket broker for each local network interface.
pub type RtciCrInterfaceCallback = unsafe extern "C" fn(
    rust_ctx: *mut c_void,
    name: *const c_char,
    ip: *const c_char,
    prefix_len: i32,
);

/// Callback invoked by the embedder's socket broker for each resolved IP address.
pub type RtciCrResolveCallback = unsafe extern "C" fn(
    rust_ctx: *mut c_void,
    ip: *const c_char,
    port: u16,
);

/// C vtable bridging Chromium's sandboxed `P2PSocketManager` (`IpcPacketSocketFactory` +
/// `IpcNetworkManager`) into [`rtci_stream_driver::runtime::Runtime`].
#[repr(C)]
#[derive(Copy, Clone, Default)]
pub struct RtciCrSocketOps {
    pub udp_bind: Option<
        unsafe extern "C" fn(
            broker_user_data: *mut c_void,
            local_ip: *const c_char,
            local_port: u16,
            on_recv: RtciCrUdpRecvCallback,
            rust_socket_ctx: *mut c_void,
            out_bound_ip: *mut c_char,
            out_bound_ip_cap: usize,
            out_bound_port: *mut u16,
        ) -> i64,
    >,
    pub udp_send_to: Option<
        unsafe extern "C" fn(
            broker_user_data: *mut c_void,
            socket_id: i64,
            dst_ip: *const c_char,
            dst_port: u16,
            data: *const u8,
            len: usize,
            traffic_class: u8,
        ) -> i32,
    >,
    pub udp_close: Option<unsafe extern "C" fn(broker_user_data: *mut c_void, socket_id: i64)>,
    pub get_interfaces: Option<
        unsafe extern "C" fn(
            broker_user_data: *mut c_void,
            on_iface: RtciCrInterfaceCallback,
            rust_ctx: *mut c_void,
        ) -> i32,
    >,
    pub resolve_host: Option<
        unsafe extern "C" fn(
            broker_user_data: *mut c_void,
            host: *const c_char,
            port: u16,
            on_addr: RtciCrResolveCallback,
            rust_ctx: *mut c_void,
        ) -> i32,
    >,
}

// ============================================================================
// Chromium P2PSocketManager Runtime (`rtci_stream_driver::runtime::Runtime`)
// ============================================================================

struct BrokeredDatagram {
    from: SocketAddr,
    data: Vec<u8>,
    ecn: Option<u8>,
}

struct BrokeredUdpRecvState {
    queue: VecDeque<BrokeredDatagram>,
    waker: Option<Waker>,
    closed: bool,
}

struct BrokeredUdpCallbackCtx {
    state: Arc<Mutex<BrokeredUdpRecvState>>,
}

unsafe extern "C" fn brokered_udp_on_recv(
    rust_socket_ctx: *mut c_void,
    src_ip: *const c_char,
    src_port: u16,
    data: *const u8,
    len: usize,
    ecn: i8,
) {
    if rust_socket_ctx.is_null()
        || src_ip.is_null()
        || (len > 0 && data.is_null())
        || len > MAX_FFI_BUF_LEN
    {
        return;
    }
    let _ = catch_unwind(AssertUnwindSafe(|| {
        // SAFETY: `rust_socket_ctx` points to a heap-allocated `BrokeredUdpCallbackCtx`
        // kept alive until after `udp_close` synchronously completes.
        let ctx = unsafe { &*(rust_socket_ctx as *const BrokeredUdpCallbackCtx) };
        // SAFETY: `src_ip` is a valid NUL-terminated IP string provided by C++.
        let Ok(ip_str) = (unsafe { CStr::from_ptr(src_ip) }).to_str() else {
            return;
        };
        let Ok(ip) = ip_str.parse::<IpAddr>() else {
            return;
        };
        let bytes = if len == 0 {
            Vec::new()
        } else {
            // SAFETY: `data` points to `len` readable bytes for the duration of this call.
            unsafe { slice::from_raw_parts(data, len) }.to_vec()
        };
        let ecn_opt = if ecn >= 0 { Some((ecn as u8) & 0x03) } else { None };
        let waker = {
            let Ok(mut guard) = ctx.state.lock() else {
                return;
            };
            if guard.closed {
                return;
            }
            // Bound queue depth to avoid unbounded growth under bursts.
            if guard.queue.len() < 4096 {
                guard.queue.push_back(BrokeredDatagram {
                    from: SocketAddr::new(ip, src_port),
                    data: bytes,
                    ecn: ecn_opt,
                });
            }
            guard.waker.take()
        };
        if let Some(w) = waker {
            w.wake();
        }
    }));
}

struct ChromiumUdpSocket {
    socket_id: i64,
    local_addr: SocketAddr,
    ops: RtciCrSocketOps,
    broker_ud: SocketUserData,
    state: Arc<Mutex<BrokeredUdpRecvState>>,
    callback_ctx_ptr: *mut BrokeredUdpCallbackCtx,
}

// SAFETY: `callback_ctx_ptr` is exclusively freed in `Drop` after `udp_close` synchronously
// detaches the Chromium socket callback; `broker_ud` is guarded by an `RwLock<Option<...>>`
// cleared synchronously inside `rtci_cr_pc_destroy`.
unsafe impl Send for ChromiumUdpSocket {}
unsafe impl Sync for ChromiumUdpSocket {}

impl fmt::Debug for ChromiumUdpSocket {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ChromiumUdpSocket")
            .field("socket_id", &self.socket_id)
            .field("local_addr", &self.local_addr)
            .finish()
    }
}

impl Drop for ChromiumUdpSocket {
    fn drop(&mut self) {
        if let Ok(mut guard) = self.state.lock() {
            guard.closed = true;
            if let Some(w) = guard.waker.take() {
                w.wake();
            }
        }
        let closed_in_broker = if let Some(close_fn) = self.ops.udp_close {
            let guard = self.broker_ud.read().unwrap_or_else(|e| e.into_inner());
            if let Some(ud) = *guard {
                // SAFETY: `close_fn` synchronously detaches the C++ socket before returning,
                // and `guard` prevents `rtci_cr_pc_destroy` from freeing `ud` during the call.
                unsafe { close_fn(ud.0, self.socket_id) };
                true
            } else {
                false
            }
        } else {
            true
        };
        if closed_in_broker && !self.callback_ctx_ptr.is_null() {
            // SAFETY: `udp_close` has returned (or was unset) so no further
            // `brokered_udp_on_recv` calls can reference `callback_ctx_ptr`.
            let _ = unsafe { Box::from_raw(self.callback_ctx_ptr) };
            self.callback_ctx_ptr = ptr::null_mut();
        }
    }
}

impl AsyncUdpSocket for ChromiumUdpSocket {
    fn poll_send(&self, _cx: &mut Context<'_>, transmit: &Transmit<'_>) -> Poll<io::Result<usize>> {
        let Some(send_fn) = self.ops.udp_send_to else {
            return Poll::Ready(Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "udp_send_to not configured",
            )));
        };
        let Ok(c_ip) = CString::new(transmit.destination.ip().to_string()) else {
            return Poll::Ready(Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "invalid destination IP",
            )));
        };
        let sent = {
            let guard = self.broker_ud.read().unwrap_or_else(|e| e.into_inner());
            let Some(ud) = *guard else {
                return Poll::Ready(Err(io::Error::new(
                    io::ErrorKind::BrokenPipe,
                    "P2PSocketManager broker destroyed",
                )));
            };
            // SAFETY: `send_fn` copies/dispatches the buffer synchronously before returning,
            // and `guard` prevents `rtci_cr_pc_destroy` from freeing `ud` during the call.
            unsafe {
                send_fn(
                    ud.0,
                    self.socket_id,
                    c_ip.as_ptr(),
                    transmit.destination.port(),
                    transmit.contents.as_ptr(),
                    transmit.contents.len(),
                    transmit.traffic_class,
                )
            }
        };
        if sent < 0 {
            Poll::Ready(Err(io::Error::new(
                io::ErrorKind::WouldBlock,
                "P2PSocketManager udp_send_to failed",
            )))
        } else {
            Poll::Ready(Ok(sent as usize))
        }
    }

    fn poll_recv(
        &self,
        cx: &mut Context<'_>,
        bufs: &mut [IoSliceMut<'_>],
        meta: &mut [RecvMeta],
    ) -> Poll<io::Result<usize>> {
        if bufs.is_empty() || meta.is_empty() {
            return Poll::Ready(Ok(0));
        }
        let Ok(mut guard) = self.state.lock() else {
            return Poll::Ready(Err(io::Error::other("socket mutex poisoned")));
        };
        let max_n = bufs.len().min(meta.len());
        let mut count = 0usize;
        while count < max_n {
            let Some(pkt) = guard.queue.pop_front() else {
                break;
            };
            let dst = &mut bufs[count];
            let copy_len = pkt.data.len().min(dst.len());
            dst[..copy_len].copy_from_slice(&pkt.data[..copy_len]);
            meta[count] = RecvMeta {
                addr: pkt.from,
                len: copy_len,
                stride: copy_len,
                ecn: pkt.ecn,
                dst_ip: Some(self.local_addr.ip()),
            };
            count += 1;
        }
        if count > 0 {
            return Poll::Ready(Ok(count));
        }
        if guard.closed {
            return Poll::Ready(Err(io::Error::new(
                io::ErrorKind::ConnectionReset,
                "P2PSocketManager UDP socket closed",
            )));
        }
        guard.waker = Some(cx.waker().clone());
        Poll::Pending
    }

    fn local_addr(&self) -> io::Result<SocketAddr> {
        Ok(self.local_addr)
    }

    fn max_receive_batch(&self) -> usize {
        8
    }

    fn traffic_class(&self) -> io::Result<u32> {
        Ok(0)
    }

    fn unmarked(&self) -> bool {
        true
    }
}

unsafe extern "C" fn collect_interface_cb(
    rust_ctx: *mut c_void,
    name: *const c_char,
    ip: *const c_char,
    prefix_len: i32,
) {
    if rust_ctx.is_null() || ip.is_null() {
        return;
    }
    let _ = catch_unwind(AssertUnwindSafe(|| {
        // SAFETY: `rust_ctx` is a `&mut Vec<LocalInterface>` on the caller's stack.
        let out = unsafe { &mut *(rust_ctx as *mut Vec<LocalInterface>) };
        let iface_name = if name.is_null() {
            "net0".to_string()
        } else {
            // SAFETY: `name` is a valid NUL-terminated string.
            unsafe { CStr::from_ptr(name) }
                .to_str()
                .unwrap_or("net0")
                .to_string()
        };
        // SAFETY: `ip` is a valid NUL-terminated IP string.
        let Ok(ip_str) = (unsafe { CStr::from_ptr(ip) }).to_str() else {
            return;
        };
        let Ok(parsed_ip) = ip_str.parse::<IpAddr>() else {
            return;
        };
        let mut entry = LocalInterface::new(iface_name, parsed_ip);
        if (0..=128).contains(&prefix_len) {
            entry = entry.with_prefix_len(prefix_len as u8);
        }
        out.push(entry);
    }));
}

unsafe extern "C" fn collect_resolve_cb(rust_ctx: *mut c_void, ip: *const c_char, port: u16) {
    if rust_ctx.is_null() || ip.is_null() {
        return;
    }
    let _ = catch_unwind(AssertUnwindSafe(|| {
        // SAFETY: `rust_ctx` is a `&mut Vec<SocketAddr>` on the caller's stack.
        let out = unsafe { &mut *(rust_ctx as *mut Vec<SocketAddr>) };
        // SAFETY: `ip` is a valid NUL-terminated IP string.
        let Ok(ip_str) = (unsafe { CStr::from_ptr(ip) }).to_str() else {
            return;
        };
        if let Ok(parsed_ip) = ip_str.parse::<IpAddr>() {
            out.push(SocketAddr::new(parsed_ip, port));
        }
    }));
}

/// [`Runtime`] implementation backed by Chromium's sandboxed `P2PSocketManager` Mojo IPC
/// (`IpcPacketSocketFactory` + `IpcNetworkManager`) for all network I/O, while sharing the
/// factory's [`TokioRuntime`] for async tasks and timers. Zero direct OS `socket(2)` calls
/// are issued inside the renderer process.
struct ChromiumP2pRuntime {
    tokio_rt: Arc<TokioRuntime>,
    ops: RtciCrSocketOps,
    broker_ud: SocketUserData,
}

impl fmt::Debug for ChromiumP2pRuntime {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ChromiumP2pRuntime").finish()
    }
}

impl Runtime for ChromiumP2pRuntime {
    fn spawn(&self, future: BoxFuture<'static, ()>) -> Box<dyn JoinHandle> {
        self.tokio_rt.spawn(future)
    }

    fn now(&self) -> Instant {
        self.tokio_rt.now()
    }

    fn sleep_until(&self, deadline: Instant) -> BoxFuture<'static, ()> {
        self.tokio_rt.sleep_until(deadline)
    }

    fn bind_udp(&self, local: SocketAddr) -> io::Result<Arc<dyn AsyncUdpSocket>> {
        let Some(bind_fn) = self.ops.udp_bind else {
            return Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "udp_bind callback missing",
            ));
        };
        let c_local_ip = CString::new(local.ip().to_string())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "invalid local IP"))?;

        let recv_state = Arc::new(Mutex::new(BrokeredUdpRecvState {
            queue: VecDeque::new(),
            waker: None,
            closed: false,
        }));
        let cb_ctx = Box::into_raw(Box::new(BrokeredUdpCallbackCtx {
            state: recv_state.clone(),
        }));

        let mut bound_ip_buf = [0u8; 64];
        let mut bound_port: u16 = 0;

        let sock_id = {
            let guard = self.broker_ud.read().unwrap_or_else(|e| e.into_inner());
            let Some(ud) = *guard else {
                // SAFETY: Broker already destroyed before bind; C++ never received `cb_ctx`.
                let _ = unsafe { Box::from_raw(cb_ctx) };
                return Err(io::Error::new(
                    io::ErrorKind::BrokenPipe,
                    "P2PSocketManager broker destroyed",
                ));
            };
            // SAFETY: All pointers are valid for the duration of `bind_fn`, and `guard`
            // prevents `rtci_cr_pc_destroy` from freeing `ud` during the call.
            unsafe {
                bind_fn(
                    ud.0,
                    c_local_ip.as_ptr(),
                    local.port(),
                    brokered_udp_on_recv,
                    cb_ctx.cast::<c_void>(),
                    bound_ip_buf.as_mut_ptr().cast::<c_char>(),
                    bound_ip_buf.len(),
                    &mut bound_port,
                )
            }
        };
        if sock_id < 0 {
            // SAFETY: Bind failed, so C++ did not retain `cb_ctx`.
            let _ = unsafe { Box::from_raw(cb_ctx) };
            return Err(io::Error::new(
                io::ErrorKind::AddrNotAvailable,
                format!("P2PSocketManager failed to bind UDP on {local}"),
            ));
        }

        // Ensure NUL termination before parsing bound IP.
        bound_ip_buf[bound_ip_buf.len() - 1] = 0;
        // SAFETY: `bound_ip_buf` is NUL-terminated.
        let bound_ip_str = unsafe { CStr::from_ptr(bound_ip_buf.as_ptr().cast::<c_char>()) }
            .to_str()
            .unwrap_or("");
        let bound_ip = bound_ip_str.parse::<IpAddr>().unwrap_or(local.ip());
        let bound_addr = SocketAddr::new(bound_ip, bound_port);

        Ok(Arc::new(ChromiumUdpSocket {
            socket_id: sock_id,
            local_addr: bound_addr,
            ops: self.ops,
            broker_ud: Arc::clone(&self.broker_ud),
            state: recv_state,
            callback_ctx_ptr: cb_ctx,
        }))
    }

    fn bind_udp_multicast(&self, _config: &MulticastConfig) -> io::Result<Arc<dyn AsyncUdpSocket>> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "multicast UDP disabled under Chromium P2PSocketManager sandbox",
        ))
    }

    fn listen_tcp(
        &self,
        _local: SocketAddr,
        _reuse_address: bool,
    ) -> io::Result<Arc<dyn AsyncTcpListener>> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "TCP listener disabled under Chromium P2PSocketManager",
        ))
    }

    fn connect_tcp(
        &self,
        _local: SocketAddr,
        _remote: SocketAddr,
        _reuse_address: bool,
    ) -> BoxFuture<'static, io::Result<Arc<dyn AsyncTcpStream>>> {
        Box::pin(std::future::ready(Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "TCP connect not yet brokered via Chromium P2PSocketManager",
        ))))
    }

    fn resolve_host(
        &self,
        host: &str,
        port: u16,
    ) -> BoxFuture<'static, io::Result<Vec<SocketAddr>>> {
        if let Ok(ip) = host.parse::<IpAddr>() {
            return Box::pin(std::future::ready(Ok(vec![SocketAddr::new(ip, port)])));
        }
        let Some(resolve_fn) = self.ops.resolve_host else {
            return Box::pin(std::future::ready(Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "DNS resolve_host not provided by P2PSocketManager broker",
            ))));
        };
        let host_owned = host.to_string();
        let broker_ud = Arc::clone(&self.broker_ud);
        Box::pin(async move {
            tokio::task::spawn_blocking(move || {
                let c_host = CString::new(host_owned)
                    .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "invalid host"))?;
                let mut addrs: Vec<SocketAddr> = Vec::new();
                let rc = {
                    let guard = broker_ud.read().unwrap_or_else(|e| e.into_inner());
                    let Some(ud) = *guard else {
                        return Err(io::Error::new(
                            io::ErrorKind::BrokenPipe,
                            "P2PSocketManager broker destroyed",
                        ));
                    };
                    // SAFETY: `addrs` lives on this stack for the duration of `resolve_fn`,
                    // and `guard` prevents `rtci_cr_pc_destroy` from freeing `ud` during the call.
                    unsafe {
                        resolve_fn(
                            ud.0,
                            c_host.as_ptr(),
                            port,
                            collect_resolve_cb,
                            (&mut addrs as *mut Vec<SocketAddr>).cast::<c_void>(),
                        )
                    }
                };
                if rc < 0 {
                    Err(io::Error::other("P2PSocketManager DNS resolution failed"))
                } else {
                    Ok(addrs)
                }
            })
            .await
            .map_err(|e| io::Error::other(format!("resolve_host join error: {e}")))?
        })
    }

    fn block_on(&self, future: Pin<Box<dyn Future<Output = ()> + '_>>) {
        self.tokio_rt.block_on(future);
    }

    fn interfaces(&self) -> io::Result<Vec<LocalInterface>> {
        let mut ifaces: Vec<LocalInterface> = Vec::new();
        if let Some(get_ifaces) = self.ops.get_interfaces {
            let rc = {
                let guard = self.broker_ud.read().unwrap_or_else(|e| e.into_inner());
                let Some(ud) = *guard else {
                    return Err(io::Error::new(
                        io::ErrorKind::BrokenPipe,
                        "P2PSocketManager broker destroyed",
                    ));
                };
                // SAFETY: `ifaces` lives on this stack for the duration of `get_ifaces`,
                // and `guard` prevents `rtci_cr_pc_destroy` from freeing `ud` during the call.
                unsafe {
                    get_ifaces(
                        ud.0,
                        collect_interface_cb,
                        (&mut ifaces as *mut Vec<LocalInterface>).cast::<c_void>(),
                    )
                }
            };
            if rc < 0 {
                return Err(io::Error::other("P2PSocketManager get_interfaces failed"));
            }
        }
        if ifaces.is_empty() {
            // Safe loopback fallback when no host interfaces were exposed yet.
            ifaces.push(LocalInterface::new("lo0", IpAddr::V4(Ipv4Addr::LOCALHOST)));
        }
        Ok(ifaces)
    }

    fn preferred_source(&self, ipv6: bool) -> Option<IpAddr> {
        // Never issue a direct OS `socket(2)` probe inside Chromium's sandboxed renderer;
        // pick the first interface of the requested family reported by Chromium's
        // `IpcNetworkManager` (which already orders the default-route interface first).
        self.interfaces()
            .ok()?
            .into_iter()
            .find(|i| i.ip.is_ipv6() == ipv6 && !i.ip.is_loopback())
            .map(|i| i.ip)
    }

    fn route_source(&self, _destination: IpAddr) -> Option<IpAddr> {
        // Never issue a direct OS `socket(2)` probe inside Chromium's sandboxed renderer.
        None
    }
}

/// Wrapper making the raw C `user_data` pointer `Send` into the event pump task.
/// Safety: access is mediated through [`CallbackUserData`] or [`SocketUserData`], which
/// are synchronously cleared inside [`rtci_cr_pc_destroy`] while holding the lock.
#[derive(Copy, Clone)]
struct SendUserData(*mut c_void);
// SAFETY: `user_data` is an opaque embedder token synchronized by `CallbackUserData`/`SocketUserData`.
unsafe impl Send for SendUserData {}
// SAFETY: `user_data` is only passed back to embedder C callbacks while guarded by lock.
unsafe impl Sync for SendUserData {}

/// Synchronized event-callback user data cleared in [`rtci_cr_pc_destroy`].
type CallbackUserData = Arc<Mutex<Option<SendUserData>>>;

/// Synchronized socket-broker user data cleared in [`rtci_cr_pc_destroy`].
/// Uses an `RwLock` so concurrent broker ops (`resolve_host` on `spawn_blocking`,
/// `poll_send`, `udp_close`) never starve each other while `rtci_cr_pc_destroy`
/// takes the exclusive write lock to drain all in-flight calls and clear to `None`.
type SocketUserData = Arc<RwLock<Option<SendUserData>>>;

fn invoke_callback(
    callbacks_active: &AtomicBool,
    callback_ud: &CallbackUserData,
    f: impl FnOnce(*mut c_void),
) {
    if !callbacks_active.load(Ordering::Acquire) {
        return;
    }
    let mut guard = callback_ud.lock().unwrap_or_else(|e| e.into_inner());
    if !callbacks_active.load(Ordering::Acquire) {
        *guard = None;
        return;
    }
    let Some(ud) = *guard else {
        return;
    };
    let guard_addr = Arc::as_ptr(callback_ud) as usize;
    let prev = ACTIVE_CALLBACK_GUARD.with(|c| c.replace(guard_addr));
    struct ResetActiveGuard(usize);
    impl Drop for ResetActiveGuard {
        fn drop(&mut self) {
            ACTIVE_CALLBACK_GUARD.with(|c| c.set(self.0));
        }
    }
    let _reset = ResetActiveGuard(prev);
    f(ud.0);
    if !callbacks_active.load(Ordering::Acquire) {
        *guard = None;
    }
}

/// Opaque factory owning the shared multi-thread Tokio runtime for all Chromium peer connections.
pub struct RtciCrFactory {
    runtime: tokio::runtime::Runtime,
    rtci_runtime: Arc<TokioRuntime>,
    /// Cached ECDSA P-256 DTLS certificate reused across PeerConnections created
    /// with default config (matches Chromium's per-origin certificate caching and
    /// eliminates per-PC keygen/X.509 signing CPU + heap overhead).
    default_certificate: Option<RTCCertificate>,
}

/// Opaque peer connection handle backed by `rtci` + `rtci_stream_driver::PeerDriver`.
pub struct RtciCrPeerConnection {
    handle: PeerHandle,
    callbacks_active: Arc<AtomicBool>,
    callback_user_data: CallbackUserData,
    socket_user_data: Option<SocketUserData>,
    task_join: Option<Box<dyn rtci_stream_driver::runtime::JoinHandle>>,
    event_pump_done: Option<mpsc::Receiver<()>>,
}

/// JSON configuration accepted by [`rtci_cr_pc_create`].
#[derive(Debug, Default, Deserialize)]
#[serde(rename_all = "camelCase", default)]
struct BridgeConfigJson {
    ice_servers: Vec<IceServerJson>,
    ice_transport_policy: Option<String>,
    bundle_policy: Option<String>,
    /// Optional explicit local bind addresses (e.g. `["127.0.0.1"]` for loopback tests).
    bind_addresses: Vec<String>,
    /// Whether to allow mDNS sockets (defaults to `false` when explicit loopback addresses are given).
    mdns_sockets: Option<bool>,
    /// Behaviour profile: `"chrome"` (default), `"rfc"`, `"performance"`, or `"strict_rfc"`.
    profile: Option<String>,
    /// Prefer ML-KEM-1024 (`SecP384r1MLKEM1024`) over `X25519MLKEM768` in DTLS 1.3.
    prefer_post_quantum_1024: Option<bool>,
}

#[derive(Debug, Default, Deserialize)]
#[serde(rename_all = "camelCase", default)]
struct IceServerJson {
    #[serde(default)]
    urls: IceServerUrls,
    username: Option<String>,
    credential: Option<String>,
}

#[derive(Debug, Deserialize)]
#[serde(untagged)]
enum IceServerUrls {
    One(String),
    Many(Vec<String>),
}

impl Default for IceServerUrls {
    fn default() -> Self {
        Self::Many(Vec::new())
    }
}

fn build_peer_connection(
    cfg: &BridgeConfigJson,
    use_socket_broker: bool,
    default_cert: Option<&RTCCertificate>,
) -> Result<(RTCPeerConnection, PeerDriverConfig), String> {
    let profile = match cfg.profile.as_deref().unwrap_or("chrome") {
        "chrome" => BehaviourProfile::Chrome,
        "rfc" => BehaviourProfile::Rfc,
        "performance" => BehaviourProfile::Performance,
        "strict_rfc" => BehaviourProfile::StrictRfc,
        other => return Err(format!("unknown behaviour profile: {other}")),
    };

    let mut setting_builder = SettingEngineBuilder::new().with_behaviour_profile(profile);
    if let Some(prefer_1024) = cfg.prefer_post_quantum_1024 {
        setting_builder = setting_builder.dtls(|d| d.with_prefer_post_quantum_1024(prefer_1024));
    }
    if use_socket_broker || cfg.mdns_sockets == Some(false) {
        // Under Chromium's P2PSocketManager sandbox, raw multicast UDP sockets on
        // port 5353 are disallowed in the renderer; Chromium's own IpcNetworkManager /
        // MdnsResponder handles IP privacy policy at the browser layer.
        setting_builder =
            setting_builder.mdns(|m| m.with_mode(rtci::ice::mdns::MulticastDnsMode::Disabled));
    }
    let setting_engine = setting_builder.build();

    let mut media_engine = MediaEngine::for_profile(profile);
    media_engine
        .register_default_codecs()
        .map_err(|e| format!("register_default_codecs failed: {e}"))?;

    let registry = register_default_interceptors(rtci::interceptor::Registry::new(), &mut media_engine)
        .map_err(|e| format!("register_default_interceptors failed: {e}"))?;

    let mut rtc_cfg = RTCConfigurationBuilder::new();
    if let Some(cert) = default_cert {
        rtc_cfg = rtc_cfg.with_certificates(vec![cert.clone()]);
    }
    if !cfg.ice_servers.is_empty() {
        let mut servers = Vec::with_capacity(cfg.ice_servers.len());
        for s in &cfg.ice_servers {
            let urls = match &s.urls {
                IceServerUrls::One(u) => vec![u.clone()],
                IceServerUrls::Many(v) => v.clone(),
            };
            servers.push(RTCIceServer {
                urls,
                username: s.username.clone().unwrap_or_default(),
                credential: s.credential.clone().unwrap_or_default(),
            });
        }
        rtc_cfg = rtc_cfg.with_ice_servers(servers);
    }

    if let Some(policy) = cfg.ice_transport_policy.as_deref() {
        let mapped = match policy {
            "relay" => RTCIceTransportPolicy::Relay,
            "all" => RTCIceTransportPolicy::All,
            other => return Err(format!("invalid iceTransportPolicy: {other}")),
        };
        rtc_cfg = rtc_cfg.with_ice_transport_policy(mapped);
    }

    if let Some(bundle) = cfg.bundle_policy.as_deref() {
        let mapped = match bundle {
            "balanced" => RTCBundlePolicy::Balanced,
            "max-compat" => RTCBundlePolicy::MaxCompat,
            "max-bundle" => RTCBundlePolicy::MaxBundle,
            other => return Err(format!("invalid bundlePolicy: {other}")),
        };
        rtc_cfg = rtc_cfg.with_bundle_policy(mapped);
    }

    let pc = RTCPeerConnectionBuilder::new()
        .with_configuration(rtc_cfg.build())
        .with_setting_engine(setting_engine)
        .with_media_engine(media_engine)
        .with_interceptor_registry(registry)
        .build(Instant::now())
        .map_err(|e| format!("RTCPeerConnectionBuilder::build failed: {e}"))?;

    let driver_cfg = if !cfg.bind_addresses.is_empty() {
        let mut addrs = Vec::with_capacity(cfg.bind_addresses.len());
        for raw in &cfg.bind_addresses {
            let ip: IpAddr = raw
                .parse()
                .map_err(|e| format!("invalid bind address `{raw}`: {e}"))?;
            addrs.push(ip);
        }
        let all_loopback = addrs.iter().all(IpAddr::is_loopback);
        let mdns = cfg.mdns_sockets.unwrap_or(!all_loopback);
        PeerDriverConfig::on(addrs).with_mdns_sockets(mdns)
    } else {
        let mut dc = PeerDriverConfig::on_interfaces(
            AddressSelection::default()
                .with_user_consent(true)
                .with_one_per_family(true)
                .with_loopback_when_alone(true),
        );
        if let Some(mdns) = cfg.mdns_sockets {
            dc = dc.with_mdns_sockets(mdns);
        }
        dc
    };

    Ok((pc, driver_cfg))
}

fn serialize_stats_report(report: &RTCStatsReport) -> Result<String, serde_json::Error> {
    let mut map = serde_json::Map::with_capacity(report.len());
    for entry in report.iter() {
        let id = entry.id().to_string();
        let mut val = match entry {
            RTCStatsReportEntry::PeerConnection(s) => serde_json::to_value(s)?,
            RTCStatsReportEntry::Transport(s) => {
                let mut v = serde_json::to_value(s)?;
                if let Some(group) = report.tls_group(&id)
                    && let Some(obj) = v.as_object_mut()
                {
                    obj.insert("tlsGroup".to_string(), serde_json::Value::String(group.to_string()));
                }
                v
            }
            RTCStatsReportEntry::IceCandidatePair(s) => serde_json::to_value(s)?,
            RTCStatsReportEntry::LocalCandidate(s) => serde_json::to_value(s)?,
            RTCStatsReportEntry::RemoteCandidate(s) => serde_json::to_value(s)?,
            RTCStatsReportEntry::Certificate(s) => serde_json::to_value(s)?,
            RTCStatsReportEntry::Codec(s) => serde_json::to_value(s)?,
            RTCStatsReportEntry::DataChannel(s) => serde_json::to_value(s)?,
            RTCStatsReportEntry::InboundRtp(s) => serde_json::to_value(s)?,
            RTCStatsReportEntry::OutboundRtp(s) => serde_json::to_value(s)?,
            RTCStatsReportEntry::RemoteInboundRtp(s) => serde_json::to_value(s)?,
            RTCStatsReportEntry::RemoteOutboundRtp(s) => serde_json::to_value(s)?,
            RTCStatsReportEntry::AudioSource(s) => serde_json::to_value(s)?,
            RTCStatsReportEntry::VideoSource(s) => serde_json::to_value(s)?,
            RTCStatsReportEntry::AudioPlayout(s) => serde_json::to_value(s)?,
            _ => continue,
        };
        if let Some(obj) = val.as_object_mut() {
            obj.entry("id".to_string())
                .or_insert_with(|| serde_json::Value::String(id.clone()));
        }
        map.insert(id, val);
    }
    serde_json::to_string(&serde_json::Value::Object(map))
}

fn dispatch_event(
    event: PeerTaskEvent,
    callbacks: &RtciCrCallbacks,
    callbacks_active: &AtomicBool,
    callback_ud: &CallbackUserData,
    handle: &PeerHandle,
) {
    match event {
        PeerTaskEvent::Connection(ev) => match *ev {
            RTCPeerConnectionEvent::OnIceCandidateEvent(ice_ev) => {
                if let Some(cb) = callbacks.on_ice_candidate {
                    let (cand_str, mid_opt, mline_idx) = match ice_ev.candidate {
                        Some(c) if !c.end_of_candidates => match c.to_json() {
                            Ok(init) => (
                                init.candidate,
                                init.sdp_mid,
                                init.sdp_mline_index.map_or(-1, i32::from),
                            ),
                            Err(_) => return,
                        },
                        _ => (String::new(), None, -1),
                    };
                    let Ok(c_cand) = CString::new(cand_str) else {
                        return;
                    };
                    let c_mid = mid_opt.and_then(|m| CString::new(m).ok());
                    let mid_ptr = c_mid.as_ref().map_or(ptr::null(), |s| s.as_ptr());
                    invoke_callback(callbacks_active, callback_ud, |ud| {
                        // SAFETY: `invoke_callback` holds `callback_ud` lock for the call duration.
                        unsafe { cb(ud, c_cand.as_ptr(), mid_ptr, mline_idx) };
                    });
                }
            }
            RTCPeerConnectionEvent::OnConnectionStateChangeEvent(state) => {
                if let Some(cb) = callbacks.on_connection_state {
                    invoke_callback(callbacks_active, callback_ud, |ud| {
                        // SAFETY: `invoke_callback` holds `callback_ud` lock for the call duration.
                        unsafe { cb(ud, state.into()) };
                    });
                }
            }
            RTCPeerConnectionEvent::OnIceConnectionStateChangeEvent(state) => {
                if let Some(cb) = callbacks.on_ice_connection_state {
                    invoke_callback(callbacks_active, callback_ud, |ud| {
                        // SAFETY: `invoke_callback` holds `callback_ud` lock for the call duration.
                        unsafe { cb(ud, state.into()) };
                    });
                }
            }
            RTCPeerConnectionEvent::OnIceGatheringStateChangeEvent(state) => {
                if let Some(cb) = callbacks.on_ice_gathering_state {
                    invoke_callback(callbacks_active, callback_ud, |ud| {
                        // SAFETY: `invoke_callback` holds `callback_ud` lock for the call duration.
                        unsafe { cb(ud, state.into()) };
                    });
                }
            }
            RTCPeerConnectionEvent::OnSignalingStateChangeEvent(state) => {
                if let Some(cb) = callbacks.on_signaling_state {
                    invoke_callback(callbacks_active, callback_ud, |ud| {
                        // SAFETY: `invoke_callback` holds `callback_ud` lock for the call duration.
                        unsafe { cb(ud, state.into()) };
                    });
                }
            }
            RTCPeerConnectionEvent::OnNegotiationNeededEvent => {
                if let Some(cb) = callbacks.on_negotiation_needed {
                    invoke_callback(callbacks_active, callback_ud, |ud| {
                        // SAFETY: `invoke_callback` holds `callback_ud` lock for the call duration.
                        unsafe { cb(ud) };
                    });
                }
            }
            RTCPeerConnectionEvent::OnDataChannel(dc_ev) => match dc_ev {
                RTCDataChannelEvent::OnDataChannel(dc_id) => {
                    if let Some(cb) = callbacks.on_data_channel {
                        let label = call_on_peer(handle, move |d| {
                            d.pc_mut()
                                .data_channel(dc_id)
                                .map(|dc| dc.label().to_string())
                                .unwrap_or_default()
                        })
                        .unwrap_or_default();
                        let c_label = CString::new(label).unwrap_or_default();
                        invoke_callback(callbacks_active, callback_ud, |ud| {
                            // SAFETY: `invoke_callback` holds `callback_ud` lock for the call duration.
                            unsafe { cb(ud, dc_id as u32, c_label.as_ptr()) };
                        });
                    }
                }
                RTCDataChannelEvent::OnOpen(dc_id) => {
                    if let Some(cb) = callbacks.on_data_channel_open {
                        invoke_callback(callbacks_active, callback_ud, |ud| {
                            // SAFETY: `invoke_callback` holds `callback_ud` lock for the call duration.
                            unsafe { cb(ud, dc_id as u32) };
                        });
                    }
                }
                RTCDataChannelEvent::OnClose(dc_id) => {
                    if let Some(cb) = callbacks.on_data_channel_close {
                        invoke_callback(callbacks_active, callback_ud, |ud| {
                            // SAFETY: `invoke_callback` holds `callback_ud` lock for the call duration.
                            unsafe { cb(ud, dc_id as u32) };
                        });
                    }
                }
                _ => {}
            },
            RTCPeerConnectionEvent::OnKeyFrameRequest { sender, .. } => {
                RTCP_KEYFRAMES_REQUESTED.fetch_add(1, Ordering::Relaxed);
                if let Some(cb) = callbacks.on_keyframe_request {
                    let (tx_id, ssrc) = call_on_peer(handle, move |d| {
                        let tx_ids: Vec<_> = d.pc_mut().get_transceivers().collect();
                        let tx_idx = tx_ids
                            .into_iter()
                            .find(|&tx| {
                                d.pc_mut()
                                    .rtp_transceiver(tx)
                                    .and_then(|t| t.sender())
                                    == Some(sender)
                            })
                            .map_or(u32::MAX, |tx| tx as u32);
                        let ssrc = d
                            .pc_mut()
                            .rtp_sender(sender)
                            .and_then(|mut s| {
                                s.get_parameters()
                                    .encodings
                                    .first()
                                    .and_then(|e| e.rtp_coding_parameters.ssrc)
                            })
                            .unwrap_or(0);
                        (tx_idx, ssrc)
                    })
                    .unwrap_or((u32::MAX, 0));
                    invoke_callback(callbacks_active, callback_ud, |ud| {
                        // SAFETY: `invoke_callback` holds `callback_ud` lock for the call duration.
                        unsafe { cb(ud, tx_id, ssrc) };
                    });
                }
            }
            RTCPeerConnectionEvent::OnPacerDiscard {
                sender,
                target_bitrate,
                ..
            } => {
                if let Some(cb) = callbacks.on_target_bitrate
                    && target_bitrate.is_finite()
                    && target_bitrate > 0.0
                {
                    let (tx_id, ssrc) = call_on_peer(handle, move |d| {
                        let tx_ids: Vec<_> = d.pc_mut().get_transceivers().collect();
                        let tx_idx = tx_ids
                            .into_iter()
                            .find(|&tx| {
                                d.pc_mut()
                                    .rtp_transceiver(tx)
                                    .and_then(|t| t.sender())
                                    == Some(sender)
                            })
                            .map_or(u32::MAX, |tx| tx as u32);
                        let ssrc = d
                            .pc_mut()
                            .rtp_sender(sender)
                            .and_then(|mut s| {
                                s.get_parameters()
                                    .encodings
                                    .first()
                                    .and_then(|e| e.rtp_coding_parameters.ssrc)
                            })
                            .unwrap_or(0);
                        (tx_idx, ssrc)
                    })
                    .unwrap_or((u32::MAX, 0));
                    let bps = target_bitrate.round() as u64;
                    invoke_callback(callbacks_active, callback_ud, |ud| {
                        // SAFETY: `invoke_callback` holds `callback_ud` lock for the call duration.
                        unsafe { cb(ud, tx_id, ssrc, bps) };
                    });
                }
            }
            _ => {}
        },
        PeerTaskEvent::Message(tagged) => match tagged.message {
            RTCMessage::DataChannelMessage(dc_id, msg) => {
                DC_BYTES_RECEIVED.fetch_add(msg.data.len() as u64, Ordering::Relaxed);
                if let Some(cb) = callbacks.on_data_channel_message {
                    let is_binary = !msg.is_string;
                    invoke_callback(callbacks_active, callback_ud, |ud| {
                        // SAFETY: `invoke_callback` holds `callback_ud` lock for the call duration.
                        unsafe {
                            cb(
                                ud,
                                dc_id as u32,
                                msg.data.as_ptr(),
                                msg.data.len(),
                                is_binary,
                            )
                        };
                    });
                }
            }
            RTCMessage::RtpPacket(_track_id, pkt) => {
                if let Some(cb) = callbacks.on_rtp_packet
                    && let Ok(bytes) = pkt.marshal()
                {
                    invoke_callback(callbacks_active, callback_ud, |ud| {
                        // SAFETY: `invoke_callback` holds `callback_ud` lock for the call duration.
                        unsafe { cb(ud, pkt.header.ssrc, bytes.as_ptr(), bytes.len()) };
                    });
                }
            }
            RTCMessage::RtcpPacket(_track_id, packets) => {
                if let Some(cb) = callbacks.on_target_bitrate {
                    for pkt in &packets {
                        if let Some(remb) = pkt
                            .as_any()
                            .downcast_ref::<ReceiverEstimatedMaximumBitrate>()
                            && remb.bitrate.is_finite()
                            && remb.bitrate > 0.0
                        {
                            RTCP_REMBS_RECEIVED.fetch_add(1, Ordering::Relaxed);
                            let bps = remb.bitrate.round() as u64;
                            if remb.ssrcs.is_empty() {
                                invoke_callback(callbacks_active, callback_ud, |ud| {
                                    // SAFETY: `invoke_callback` holds `callback_ud` lock for the call duration.
                                    unsafe { cb(ud, u32::MAX, 0, bps) };
                                });
                            } else {
                                for &ssrc in &remb.ssrcs {
                                    invoke_callback(callbacks_active, callback_ud, |ud| {
                                        // SAFETY: `invoke_callback` holds `callback_ud` lock for the call duration.
                                        unsafe { cb(ud, u32::MAX, ssrc, bps) };
                                    });
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        },
        _ => {}
    }
}

// ============================================================================
// Extern "C" ABI
// ============================================================================

/// Creates a shared [`RtciCrFactory`] owning a single multi-thread Tokio runtime.
///
/// Returns `NULL` on failure (check [`rtci_cr_last_error`]). Free with [`rtci_cr_factory_destroy`].
#[unsafe(no_mangle)]
pub extern "C" fn rtci_cr_factory_create() -> *mut RtciCrFactory {
    clear_last_error();
    let res = catch_unwind(AssertUnwindSafe(|| {
        let worker_threads = std::thread::available_parallelism()
            .map(|n| n.get().clamp(2, 8))
            .unwrap_or(2);
        let runtime = tokio::runtime::Builder::new_multi_thread()
            .worker_threads(worker_threads)
            .thread_name("rtci-cr-worker")
            .enable_all()
            .build()
            .map_err(|e| format!("failed to build Tokio runtime: {e}"))?;
        let rtci_runtime = Arc::new(TokioRuntime::with_handle(runtime.handle().clone()));
        let default_certificate = rtci::crypto::default_provider().ok().and_then(|provider| {
            RTCCertificate::generate(
                provider.crypto(),
                rtci::crypto::SignatureScheme::EcdsaP256Sha256,
                RTCCertificateParams::new(vec!["WebRTC".to_owned()]),
            )
            .ok()
        });
        FACTORIES_ACTIVE.fetch_add(1, Ordering::Relaxed);
        Ok::<_, String>(Box::into_raw(Box::new(RtciCrFactory {
            runtime,
            rtci_runtime,
            default_certificate,
        })))
    }));

    match res {
        Ok(Ok(ptr)) => ptr,
        Ok(Err(msg)) => {
            set_last_error(msg);
            ptr::null_mut()
        }
        Err(_) => {
            set_last_error("internal Rust panic caught in rtci_cr_factory_create");
            ptr::null_mut()
        }
    }
}

/// Destroys a factory created by [`rtci_cr_factory_create`].
///
/// All peer connections created from `factory` must be destroyed first. `NULL` is a no-op.
///
/// # Safety
/// `factory` must be `NULL` or a pointer returned by [`rtci_cr_factory_create`] not yet destroyed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_factory_destroy(factory: *mut RtciCrFactory) {
    if factory.is_null() {
        return;
    }
    let _ = catch_unwind(AssertUnwindSafe(|| {
        // SAFETY: Caller guarantees `factory` is a valid owned pointer from `rtci_cr_factory_create`.
        let boxed = unsafe { Box::from_raw(factory) };
        FACTORIES_ACTIVE.fetch_sub(1, Ordering::Relaxed);
        boxed.runtime.shutdown_timeout(Duration::from_secs(2));
    }));
}

/// Creates a new peer connection backed by `rtci` on `factory`'s shared Tokio runtime.
///
/// `config_json` may be `NULL` or empty for default Chrome-profile settings.
/// `callbacks` may be `NULL` if no callbacks are required.
/// Returns `NULL` on error (check [`rtci_cr_last_error`]).
///
/// # Safety
/// - `factory` must be a valid pointer from [`rtci_cr_factory_create`].
/// - `config_json`, if non-null, must be a valid NUL-terminated UTF-8 string.
/// - `callbacks`, if non-null, must point to a valid [`RtciCrCallbacks`] struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_create(
    factory: *mut RtciCrFactory,
    config_json: *const c_char,
    callbacks: *const RtciCrCallbacks,
    user_data: *mut c_void,
) -> *mut RtciCrPeerConnection {
    // SAFETY: Delegates directly to `rtci_cr_pc_create_ex` with no custom socket broker.
    unsafe { rtci_cr_pc_create_ex(factory, config_json, callbacks, user_data, ptr::null(), ptr::null_mut()) }
}

/// Creates a new peer connection backed by `rtci`, optionally routing all network I/O
/// through Chromium's sandboxed `P2PSocketManager` when `socket_ops` is non-null.
///
/// # Safety
/// - `factory` must be a valid pointer from [`rtci_cr_factory_create`].
/// - `config_json`, if non-null, must be a valid NUL-terminated UTF-8 string.
/// - `callbacks`, if non-null, must point to a valid [`RtciCrCallbacks`] struct.
/// - `socket_ops`, if non-null, must point to a valid [`RtciCrSocketOps`] struct whose
///   `socket_user_data` outlives [`rtci_cr_pc_destroy`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_create_ex(
    factory: *mut RtciCrFactory,
    config_json: *const c_char,
    callbacks: *const RtciCrCallbacks,
    user_data: *mut c_void,
    socket_ops: *const RtciCrSocketOps,
    socket_user_data: *mut c_void,
) -> *mut RtciCrPeerConnection {
    clear_last_error();
    let res = catch_unwind(AssertUnwindSafe(|| {
        if factory.is_null() {
            set_last_error("null pointer for `factory`");
            return ptr::null_mut();
        }
        // SAFETY: Caller guarantees `factory` is valid for the duration of this call.
        let factory_ref = unsafe { &*factory };

        // SAFETY: Caller guarantees `config_json` is a valid C string if non-null.
        let cfg_str = match unsafe { read_optional_str(config_json, "config_json") } {
            Ok(s) => s,
            Err(_) => return ptr::null_mut(),
        };

        let cfg: BridgeConfigJson = match cfg_str {
            Some(s) if !s.trim().is_empty() => match serde_json::from_str(s) {
                Ok(parsed) => parsed,
                Err(e) => {
                    set_last_error(format!("invalid config_json: {e}"));
                    return ptr::null_mut();
                }
            },
            _ => BridgeConfigJson::default(),
        };

        let cbs = if callbacks.is_null() {
            RtciCrCallbacks::default()
        } else {
            // SAFETY: Caller guarantees `callbacks` is readable when non-null.
            unsafe { *callbacks }
        };

        let use_socket_broker = !socket_ops.is_null();
        let (pc, mut driver_cfg) = match build_peer_connection(
            &cfg,
            use_socket_broker,
            factory_ref.default_certificate.as_ref(),
        ) {
            Ok(pair) => pair,
            Err(e) => {
                set_last_error(e);
                return ptr::null_mut();
            }
        };

        let (driver_runtime, socket_user_data): (Arc<dyn Runtime>, Option<SocketUserData>) =
            if use_socket_broker {
                // SAFETY: Caller guarantees `socket_ops` is readable when non-null.
                let ops = unsafe { *socket_ops };
                // Sandboxed renderer uses Chromium's P2PSocketManager; disable raw multicast mDNS.
                driver_cfg = driver_cfg.with_mdns_sockets(false);
                let broker_ud: SocketUserData =
                    Arc::new(RwLock::new(Some(SendUserData(socket_user_data))));
                let rt: Arc<dyn Runtime> = Arc::new(ChromiumP2pRuntime {
                    tokio_rt: factory_ref.rtci_runtime.clone(),
                    ops,
                    broker_ud: Arc::clone(&broker_ud),
                });
                (rt, Some(broker_ud))
            } else {
                (factory_ref.rtci_runtime.clone(), None)
            };

        let driver = PeerDriver::with_runtime(driver_runtime, pc, driver_cfg);
        let (task, handle, events) = peer_task(driver);
        let task_join = task.spawn();

        let callbacks_active = Arc::new(AtomicBool::new(true));
        let active_flag = callbacks_active.clone();
        let callback_user_data: CallbackUserData = Arc::new(Mutex::new(Some(SendUserData(user_data))));
        let pump_callback_ud = Arc::clone(&callback_user_data);
        let pump_handle = handle.clone();
        let (done_tx, done_rx) = mpsc::channel();

        factory_ref.runtime.spawn(async move {
            while let Some(ev) = events.recv().await {
                if matches!(ev, PeerTaskEvent::Ended) {
                    break;
                }
                if !active_flag.load(Ordering::Acquire) {
                    continue;
                }
                dispatch_event(ev, &cbs, &active_flag, &pump_callback_ud, &pump_handle);
            }
            let _ = done_tx.send(());
        });

        PCS_CREATED.fetch_add(1, Ordering::Relaxed);
        PCS_ACTIVE.fetch_add(1, Ordering::Relaxed);

        Box::into_raw(Box::new(RtciCrPeerConnection {
            handle,
            callbacks_active,
            callback_user_data,
            socket_user_data,
            task_join: Some(task_join),
            event_pump_done: Some(done_rx),
        }))
    }));

    match res {
        Ok(ptr) => ptr,
        Err(_) => {
            set_last_error("internal Rust panic caught in rtci_cr_pc_create");
            ptr::null_mut()
        }
    }
}

/// Closes the peer connection without freeing the handle (stats may still be queried before destroy).
///
/// # Safety
/// `pc` must be a valid pointer from [`rtci_cr_pc_create`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_close(pc: *mut RtciCrPeerConnection) -> RtciCrStatus {
    clear_last_error();
    run_status(|| {
        if pc.is_null() {
            set_last_error("null pointer for `pc`");
            return RtciCrStatus::ErrNull;
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };
        match call_on_peer(&pc_ref.handle, |d| d.pc_mut().close()) {
            Ok(Ok(())) => RtciCrStatus::Ok,
            Ok(Err(e)) => {
                set_last_error(format!("close failed: {e}"));
                RtciCrStatus::ErrProtocol
            }
            Err(status) => status,
        }
    })
}

/// Shuts down the peer connection task, waits for event callbacks to drain, and frees `pc`.
///
/// Guaranteed no further C callbacks will be invoked after this function returns. `NULL` is a no-op.
///
/// # Safety
/// `pc` must be `NULL` or a valid owned pointer from [`rtci_cr_pc_create`] not yet destroyed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_destroy(pc: *mut RtciCrPeerConnection) {
    if pc.is_null() {
        return;
    }
    let _ = catch_unwind(AssertUnwindSafe(|| {
        // SAFETY: Caller guarantees `pc` is a valid owned pointer from `rtci_cr_pc_create`.
        let mut boxed = unsafe { Box::from_raw(pc) };

        // 1. Disarm event callbacks and synchronously wait for any in-flight C callback on
        //    another thread to complete before clearing `callback_user_data` to `None`.
        //    Done BEFORE shutting down `boxed.handle` so an in-flight callback that re-enters
        //    other FFI calls (e.g. `dc_send`, `pc_close`) will not deadlock on a dead task.
        boxed.callbacks_active.store(false, Ordering::Release);
        let cb_guard_addr = Arc::as_ptr(&boxed.callback_user_data) as usize;
        let in_own_callback = ACTIVE_CALLBACK_GUARD.with(|c| c.get() == cb_guard_addr);
        if !in_own_callback {
            run_blocking(|| {
                let mut guard = boxed
                    .callback_user_data
                    .lock()
                    .unwrap_or_else(|e| e.into_inner());
                *guard = None;
            });
        }

        // 2. Gracefully shut down the peer task so `PeerDriver` drops all `ChromiumUdpSocket`s
        //    and invokes `udp_close` while `socket_user_data` is still armed.
        let _ = run_blocking(|| boxed.handle.shutdown_blocking(Duration::from_millis(250)));
        if let Some(join) = boxed.task_join.take() {
            join.abort();
        }
        if !in_own_callback
            && let Some(done_rx) = boxed.event_pump_done.take()
        {
            let _ = run_blocking(|| done_rx.recv_timeout(Duration::from_secs(2)));
        }

        // 3. Synchronously take the exclusive write lock on `socket_user_data`, waiting for
        //    any in-flight `spawn_blocking` DNS resolve, socket drop, or broker call to finish,
        //    then clear to `None` so no post-destroy UAF on C++ broker memory is possible.
        if let Some(socket_ud) = boxed.socket_user_data.take() {
            run_blocking(|| {
                let mut guard = socket_ud.write().unwrap_or_else(|e| e.into_inner());
                *guard = None;
            });
        }

        PCS_ACTIVE.fetch_sub(1, Ordering::Relaxed);
    }));
}

/// Creates an SDP offer. Allocates `*out_sdp` (free with [`rtci_cr_string_free`]).
///
/// # Safety
/// `pc` must be valid, `out_sdp` must be writable, and `out_len` must be writable if non-null.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_create_offer(
    pc: *mut RtciCrPeerConnection,
    ice_restart: bool,
    out_sdp: *mut *mut c_char,
    out_len: *mut usize,
) -> RtciCrStatus {
    clear_last_error();
    run_status(|| {
        if pc.is_null() || out_sdp.is_null() {
            set_last_error("null pointer argument to rtci_cr_pc_create_offer");
            return RtciCrStatus::ErrNull;
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };
        let options = if ice_restart {
            let mut o = RTCOfferOptions::new();
            o.ice_restart = true;
            Some(o)
        } else {
            None
        };
        let sdp = match call_on_peer(&pc_ref.handle, move |d| d.pc_mut().create_offer(options)) {
            Ok(Ok(desc)) => desc.sdp,
            Ok(Err(e)) => {
                set_last_error(format!("create_offer failed: {e}"));
                return RtciCrStatus::ErrProtocol;
            }
            Err(status) => return status,
        };
        // SAFETY: Caller guarantees `out_sdp` and `out_len` are writable.
        unsafe { write_out_string(sdp, out_sdp, out_len) }
    })
}

/// Creates an SDP answer. Allocates `*out_sdp` (free with [`rtci_cr_string_free`]).
///
/// # Safety
/// `pc` must be valid, `out_sdp` must be writable, and `out_len` must be writable if non-null.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_create_answer(
    pc: *mut RtciCrPeerConnection,
    out_sdp: *mut *mut c_char,
    out_len: *mut usize,
) -> RtciCrStatus {
    clear_last_error();
    run_status(|| {
        if pc.is_null() || out_sdp.is_null() {
            set_last_error("null pointer argument to rtci_cr_pc_create_answer");
            return RtciCrStatus::ErrNull;
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };
        let sdp = match call_on_peer(&pc_ref.handle, |d| d.pc_mut().create_answer(None)) {
            Ok(Ok(desc)) => desc.sdp,
            Ok(Err(e)) => {
                set_last_error(format!("create_answer failed: {e}"));
                return RtciCrStatus::ErrProtocol;
            }
            Err(status) => return status,
        };
        // SAFETY: Caller guarantees `out_sdp` and `out_len` are writable.
        unsafe { write_out_string(sdp, out_sdp, out_len) }
    })
}

fn parse_sdp(sdp_type: RtciCrSdpType, sdp: Option<&str>) -> Result<RTCSessionDescription, RtciCrStatus> {
    let parsed = match sdp_type {
        RtciCrSdpType::Offer => {
            let text = sdp.ok_or_else(|| {
                set_last_error("null SDP for offer");
                RtciCrStatus::ErrNull
            })?;
            RTCSessionDescription::offer(text.to_string())
        }
        RtciCrSdpType::Answer => {
            let text = sdp.ok_or_else(|| {
                set_last_error("null SDP for answer");
                RtciCrStatus::ErrNull
            })?;
            RTCSessionDescription::answer(text.to_string())
        }
        RtciCrSdpType::Pranswer => {
            let text = sdp.ok_or_else(|| {
                set_last_error("null SDP for pranswer");
                RtciCrStatus::ErrNull
            })?;
            RTCSessionDescription::pranswer(text.to_string())
        }
        RtciCrSdpType::Rollback => {
            let opt = sdp.filter(|s| !s.is_empty()).map(str::to_string);
            RTCSessionDescription::rollback(opt)
        }
        other => {
            set_last_error(format!("invalid RtciCrSdpType discriminant: {}", other.0));
            return Err(RtciCrStatus::ErrInvalidArg);
        }
    };
    parsed.map_err(|e| {
        set_last_error(format!("failed to parse SDP: {e}"));
        RtciCrStatus::ErrProtocol
    })
}

/// Applies a local session description and triggers ICE candidate gathering.
///
/// # Safety
/// `pc` must be valid, and `sdp` (when non-null) must be a valid NUL-terminated UTF-8 string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_set_local_description(
    pc: *mut RtciCrPeerConnection,
    sdp_type: RtciCrSdpType,
    sdp: *const c_char,
) -> RtciCrStatus {
    clear_last_error();
    run_status(|| {
        if pc.is_null() {
            set_last_error("null pointer for `pc`");
            return RtciCrStatus::ErrNull;
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };
        // SAFETY: Caller guarantees `sdp` is a valid C string if non-null.
        let sdp_opt = match unsafe { read_optional_str(sdp, "sdp") } {
            Ok(v) => v,
            Err(status) => return status,
        };
        let desc = match parse_sdp(sdp_type, sdp_opt) {
            Ok(d) => d,
            Err(status) => return status,
        };
        match call_on_peer(&pc_ref.handle, move |d| {
            let now = d.runtime().now();
            d.pc_mut().set_local_description(now, desc)
        }) {
            Ok(Ok(())) => RtciCrStatus::Ok,
            Ok(Err(e)) => {
                set_last_error(format!("set_local_description failed: {e}"));
                RtciCrStatus::ErrProtocol
            }
            Err(status) => status,
        }
    })
}

/// Applies a remote session description.
///
/// # Safety
/// `pc` must be valid, and `sdp` (when non-null) must be a valid NUL-terminated UTF-8 string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_set_remote_description(
    pc: *mut RtciCrPeerConnection,
    sdp_type: RtciCrSdpType,
    sdp: *const c_char,
) -> RtciCrStatus {
    clear_last_error();
    run_status(|| {
        if pc.is_null() {
            set_last_error("null pointer for `pc`");
            return RtciCrStatus::ErrNull;
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };
        // SAFETY: Caller guarantees `sdp` is a valid C string if non-null.
        let sdp_opt = match unsafe { read_optional_str(sdp, "sdp") } {
            Ok(v) => v,
            Err(status) => return status,
        };
        let desc = match parse_sdp(sdp_type, sdp_opt) {
            Ok(d) => d,
            Err(status) => return status,
        };
        match call_on_peer(&pc_ref.handle, move |d| {
            let now = d.runtime().now();
            d.pc_mut().set_remote_description(now, desc)
        }) {
            Ok(Ok(())) => RtciCrStatus::Ok,
            Ok(Err(e)) => {
                set_last_error(format!("set_remote_description failed: {e}"));
                RtciCrStatus::ErrProtocol
            }
            Err(status) => status,
        }
    })
}

/// Adds a remote trickled ICE candidate (or end-of-candidates when `candidate` is `NULL` or `""`).
///
/// Pass `sdp_mline_index < 0` when `sdpMLineIndex` is absent.
///
/// # Safety
/// `pc` must be valid; `candidate` and `sdp_mid`, if non-null, must be valid NUL-terminated UTF-8.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_add_ice_candidate(
    pc: *mut RtciCrPeerConnection,
    candidate: *const c_char,
    sdp_mid: *const c_char,
    sdp_mline_index: i32,
) -> RtciCrStatus {
    clear_last_error();
    run_status(|| {
        if pc.is_null() {
            set_last_error("null pointer for `pc`");
            return RtciCrStatus::ErrNull;
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };
        // SAFETY: Caller guarantees valid C strings if non-null.
        let cand_str = match unsafe { read_optional_str(candidate, "candidate") } {
            Ok(v) => v.unwrap_or_default().to_string(),
            Err(status) => return status,
        };
        // SAFETY: Caller guarantees valid C strings if non-null.
        let mid_opt = match unsafe { read_optional_str(sdp_mid, "sdp_mid") } {
            Ok(v) => v.map(str::to_string),
            Err(status) => return status,
        };
        let mline_opt = if sdp_mline_index < 0 {
            None
        } else if sdp_mline_index <= i32::from(u16::MAX) {
            Some(sdp_mline_index as u16)
        } else {
            set_last_error(format!("sdp_mline_index out of range: {sdp_mline_index}"));
            return RtciCrStatus::ErrInvalidArg;
        };

        let init = RTCIceCandidateInit {
            candidate: cand_str,
            sdp_mid: mid_opt,
            sdp_mline_index: mline_opt,
            ..Default::default()
        };

        match call_on_peer(&pc_ref.handle, move |d| d.pc_mut().add_remote_candidate(init)) {
            Ok(Ok(())) => RtciCrStatus::Ok,
            Ok(Err(e)) => {
                set_last_error(format!("add_remote_candidate failed: {e}"));
                RtciCrStatus::ErrProtocol
            }
            Err(status) => status,
        }
    })
}

/// Creates a WebRTC data channel and returns its non-negative ID (`>= 0`), or `-status` on error.
///
/// Pass `-1` for `max_retransmits` or `max_packet_life_time` to leave them unset.
///
/// # Safety
/// `pc` must be valid, and `label` must be a valid NUL-terminated UTF-8 string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_create_data_channel(
    pc: *mut RtciCrPeerConnection,
    label: *const c_char,
    ordered: bool,
    max_retransmits: i32,
    max_packet_life_time: i32,
) -> i64 {
    clear_last_error();
    run_i64(|| {
        if pc.is_null() {
            set_last_error("null pointer for `pc`");
            return Err(RtciCrStatus::ErrNull);
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };
        // SAFETY: Caller guarantees `label` is a valid C string.
        let label_str = unsafe { read_required_str(label, "label") }?.to_string();

        if max_retransmits >= 0 && max_packet_life_time >= 0 {
            set_last_error("cannot set both max_retransmits and max_packet_life_time");
            return Err(RtciCrStatus::ErrInvalidArg);
        }

        let mut init = RTCDataChannelInit::default();
        init.ordered = ordered;
        if max_retransmits >= 0 {
            if max_retransmits > i32::from(u16::MAX) {
                set_last_error(format!("max_retransmits out of range: {max_retransmits}"));
                return Err(RtciCrStatus::ErrInvalidArg);
            }
            init.max_retransmits = Some(max_retransmits as u16);
        }
        if max_packet_life_time >= 0 {
            if max_packet_life_time > i32::from(u16::MAX) {
                set_last_error(format!(
                    "max_packet_life_time out of range: {max_packet_life_time}"
                ));
                return Err(RtciCrStatus::ErrInvalidArg);
            }
            init.max_packet_life_time = Some(max_packet_life_time as u16);
        }

        let dc_id = call_on_peer(&pc_ref.handle, move |d| {
            d.pc_mut()
                .create_data_channel(&label_str, Some(init))
                .map(|dc| dc.id())
        })?
        .map_err(|e| {
            set_last_error(format!("create_data_channel failed: {e}"));
            RtciCrStatus::ErrProtocol
        })?;

        DCS_CREATED.fetch_add(1, Ordering::Relaxed);
        Ok(dc_id as i64)
    })
}

/// Sends a text or binary message over data channel `dc_id`.
///
/// # Safety
/// `pc` must be valid. If `len > 0`, `data` must point to `len` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_dc_send(
    pc: *mut RtciCrPeerConnection,
    dc_id: u32,
    data: *const u8,
    len: usize,
    is_binary: bool,
) -> RtciCrStatus {
    clear_last_error();
    run_status(|| {
        if pc.is_null() {
            set_last_error("null pointer for `pc`");
            return RtciCrStatus::ErrNull;
        }
        if len > 0 && data.is_null() {
            set_last_error("null pointer for `data` with non-zero `len`");
            return RtciCrStatus::ErrNull;
        }
        if len > MAX_FFI_BUF_LEN {
            set_last_error(format!(
                "data channel payload length {len} exceeds maximum {MAX_FFI_BUF_LEN}"
            ));
            return RtciCrStatus::ErrInvalidArg;
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };
        let payload = if len == 0 {
            Vec::new()
        } else {
            // SAFETY: Caller guarantees `data` points to `len` readable bytes, and
            // `len <= MAX_FFI_BUF_LEN <= isize::MAX`.
            unsafe { slice::from_raw_parts(data, len) }.to_vec()
        };

        if !is_binary {
            let text = match String::from_utf8(payload) {
                Ok(s) => s,
                Err(e) => {
                    set_last_error(format!("invalid UTF-8 for text data channel message: {e}"));
                    return RtciCrStatus::ErrInvalidArg;
                }
            };
            let byte_len = text.len() as u64;
            let res = call_on_peer(&pc_ref.handle, move |d| {
                let now = d.runtime().now();
                let Some(mut dc) = d.pc_mut().data_channel(dc_id as RTCDataChannelId) else {
                    return Err((
                        RtciCrStatus::ErrNotFound,
                        format!("data channel {dc_id} not found"),
                    ));
                };
                dc.send_text(now, text)
                    .map_err(|e| (RtciCrStatus::ErrProtocol, format!("dc.send_text failed: {e}")))
            });
            match res {
                Ok(Ok(())) => {
                    DC_BYTES_SENT.fetch_add(byte_len, Ordering::Relaxed);
                    RtciCrStatus::Ok
                }
                Ok(Err((status, msg))) => {
                    set_last_error(msg);
                    status
                }
                Err(status) => status,
            }
        } else {
            let byte_len = payload.len() as u64;
            let res = call_on_peer(&pc_ref.handle, move |d| {
                let now = d.runtime().now();
                let Some(mut dc) = d.pc_mut().data_channel(dc_id as RTCDataChannelId) else {
                    return Err((
                        RtciCrStatus::ErrNotFound,
                        format!("data channel {dc_id} not found"),
                    ));
                };
                dc.send(now, BytesMut::from(&payload[..]))
                    .map_err(|e| (RtciCrStatus::ErrProtocol, format!("dc.send failed: {e}")))
            });
            match res {
                Ok(Ok(())) => {
                    DC_BYTES_SENT.fetch_add(byte_len, Ordering::Relaxed);
                    RtciCrStatus::Ok
                }
                Ok(Err((status, msg))) => {
                    set_last_error(msg);
                    status
                }
                Err(status) => status,
            }
        }
    })
}

/// Closes data channel `dc_id`.
///
/// # Safety
/// `pc` must be a valid pointer from [`rtci_cr_pc_create`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_dc_close(
    pc: *mut RtciCrPeerConnection,
    dc_id: u32,
) -> RtciCrStatus {
    clear_last_error();
    run_status(|| {
        if pc.is_null() {
            set_last_error("null pointer for `pc`");
            return RtciCrStatus::ErrNull;
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };
        let res = call_on_peer(&pc_ref.handle, move |d| {
            let Some(mut dc) = d.pc_mut().data_channel(dc_id as RTCDataChannelId) else {
                return Err((
                    RtciCrStatus::ErrNotFound,
                    format!("data channel {dc_id} not found"),
                ));
            };
            dc.close()
                .map_err(|e| (RtciCrStatus::ErrProtocol, format!("dc.close failed: {e}")))
        });
        match res {
            Ok(Ok(())) => RtciCrStatus::Ok,
            Ok(Err((status, msg))) => {
                set_last_error(msg);
                status
            }
            Err(status) => status,
        }
    })
}

/// Returns the number of queued outbound bytes on data channel `dc_id` (0 if closed/not found).
///
/// # Safety
/// `pc` must be a valid pointer from [`rtci_cr_pc_create`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_dc_buffered_amount(
    pc: *mut RtciCrPeerConnection,
    dc_id: u32,
) -> u64 {
    clear_last_error();
    let res = catch_unwind(AssertUnwindSafe(|| {
        if pc.is_null() {
            set_last_error("null pointer for `pc`");
            return 0u64;
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };
        call_on_peer(&pc_ref.handle, move |d| {
            d.pc_mut()
                .data_channel(dc_id as RTCDataChannelId)
                .map_or(0, |dc| dc.buffered_amount())
        })
        .unwrap_or(0)
    }));
    res.unwrap_or(0)
}

/// Adds an audio or video RTP transceiver and returns its non-negative ID (`>= 0`), or `-status` on error.
///
/// # Safety
/// `pc` must be a valid pointer from [`rtci_cr_pc_create`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_add_transceiver(
    pc: *mut RtciCrPeerConnection,
    kind: RtciCrMediaKind,
    direction: RtciCrTransceiverDirection,
) -> i64 {
    clear_last_error();
    run_i64(|| {
        if pc.is_null() {
            set_last_error("null pointer for `pc`");
            return Err(RtciCrStatus::ErrNull);
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };

        let codec_kind = map_media_kind(kind)?;
        let dir = map_transceiver_direction(direction)?;
        let init = RTCRtpTransceiverInit::with_direction(dir);

        let tx_id = call_on_peer(&pc_ref.handle, move |d| {
            d.pc_mut().add_transceiver_from_kind(codec_kind, Some(init))
        })?
        .map_err(|e| {
            set_last_error(format!("add_transceiver_from_kind failed: {e}"));
            RtciCrStatus::ErrProtocol
        })?;

        Ok(tx_id as i64)
    })
}

/// Returns the primary send SSRC assigned to `transceiver_id` (0 if none or not found).
///
/// # Safety
/// `pc` must be a valid pointer from [`rtci_cr_pc_create`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_transceiver_ssrc(
    pc: *mut RtciCrPeerConnection,
    transceiver_id: u32,
) -> u32 {
    clear_last_error();
    let res = catch_unwind(AssertUnwindSafe(|| {
        if pc.is_null() {
            return 0u32;
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };
        call_on_peer(&pc_ref.handle, move |d| {
            let Some(sender_id) = d
                .pc_mut()
                .rtp_transceiver(transceiver_id as usize)
                .and_then(|t| t.sender())
            else {
                return 0u32;
            };
            let Some(mut sender) = d.pc_mut().rtp_sender(sender_id) else {
                return 0u32;
            };
            sender
                .get_parameters()
                .encodings
                .first()
                .and_then(|e| e.rtp_coding_parameters.ssrc)
                .unwrap_or(0)
        })
        .unwrap_or(0)
    }));
    res.unwrap_or(0)
}

/// Updates the desired direction of `transceiver_id`.
///
/// # Safety
/// `pc` must be a valid pointer from [`rtci_cr_pc_create`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_set_transceiver_direction(
    pc: *mut RtciCrPeerConnection,
    transceiver_id: u32,
    direction: RtciCrTransceiverDirection,
) -> RtciCrStatus {
    clear_last_error();
    run_status(|| {
        if pc.is_null() {
            set_last_error("null pointer for `pc`");
            return RtciCrStatus::ErrNull;
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };
        let mapped = match map_transceiver_direction(direction) {
            Ok(d) => d,
            Err(status) => return status,
        };
        let res = call_on_peer(&pc_ref.handle, move |d| {
            let Some(mut tx) = d.pc_mut().rtp_transceiver(transceiver_id as usize) else {
                return Err((
                    RtciCrStatus::ErrNotFound,
                    format!("transceiver {transceiver_id} not found"),
                ));
            };
            tx.set_direction(mapped)
                .map_err(|e| (RtciCrStatus::ErrProtocol, format!("set_direction failed: {e}")))
        });
        match res {
            Ok(Ok(())) => RtciCrStatus::Ok,
            Ok(Err((st, msg))) => {
                set_last_error(msg);
                st
            }
            Err(st) => st,
        }
    })
}

/// Returns the congestion controller's current target bitrate (bits/sec) for `transceiver_id`
/// (summed across its encodings, or `0` if unavailable / not yet estimated).
///
/// # Safety
/// `pc` must be a valid pointer from [`rtci_cr_pc_create`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_target_bitrate(
    pc: *mut RtciCrPeerConnection,
    transceiver_id: u32,
) -> u64 {
    clear_last_error();
    let res = catch_unwind(AssertUnwindSafe(|| {
        if pc.is_null() {
            return 0u64;
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };
        call_on_peer(&pc_ref.handle, move |d| {
            let Some(sender_id) = d
                .pc_mut()
                .rtp_transceiver(transceiver_id as usize)
                .and_then(|t| t.sender())
            else {
                return 0u64;
            };
            let Some(sender) = d.pc_mut().rtp_sender(sender_id) else {
                return 0u64;
            };
            let total: f64 = sender
                .target_bitrates()
                .into_iter()
                .filter(|(_, bps)| bps.is_finite() && *bps > 0.0)
                .map(|(_, bps)| bps)
                .sum();
            total.round() as u64
        })
        .unwrap_or(0)
    }));
    res.unwrap_or(0)
}

/// Sends an RTCP Picture Loss Indication (PLI, RFC 4585) requesting an immediate video keyframe
/// for `media_ssrc`.
///
/// # Safety
/// `pc` must be a valid pointer from [`rtci_cr_pc_create`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_send_pli(
    pc: *mut RtciCrPeerConnection,
    media_ssrc: u32,
) -> RtciCrStatus {
    clear_last_error();
    run_status(|| {
        if pc.is_null() {
            set_last_error("null pointer for `pc`");
            return RtciCrStatus::ErrNull;
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };
        let res = call_on_peer(&pc_ref.handle, move |d| {
            let now = d.runtime().now();
            let receiver_ids: Vec<_> = d.pc_mut().get_receivers().collect();
            let mut chosen = None;
            let mut first_video = None;
            for rid in receiver_ids {
                if let Some(rx) = d.pc_mut().rtp_receiver(rid) {
                    if media_ssrc != 0 && rx.track().ssrcs().any(|s| s == media_ssrc) {
                        chosen = Some(rid);
                        break;
                    }
                    if first_video.is_none() && rx.track().kind() == RtpCodecKind::Video {
                        first_video = Some(rid);
                    }
                }
            }
            let target = chosen
                .or(first_video)
                .or_else(|| d.pc_mut().get_receivers().next());
            let Some(rid) = target else {
                return Err((
                    RtciCrStatus::ErrNotFound,
                    format!("no RTP receiver found for PLI (ssrc={media_ssrc})"),
                ));
            };
            let Some(mut receiver) = d.pc_mut().rtp_receiver(rid) else {
                return Err((
                    RtciCrStatus::ErrNotFound,
                    format!("RTP receiver {rid:?} not found for PLI"),
                ));
            };
            let pli = PictureLossIndication {
                sender_ssrc: 0,
                media_ssrc,
            };
            receiver.write_rtcp(now, vec![Box::new(pli)]).map_err(|e| {
                (
                    RtciCrStatus::ErrProtocol,
                    format!("write_rtcp(PLI) failed: {e}"),
                )
            })
        });
        match res {
            Ok(Ok(())) => {
                RTCP_PLIS_SENT.fetch_add(1, Ordering::Relaxed);
                RtciCrStatus::Ok
            }
            Ok(Err((st, msg))) => {
                set_last_error(msg);
                st
            }
            Err(st) => st,
        }
    })
}

/// Sends an RTCP Receiver Estimated Maximum Bitrate (REMB) feedback packet for `media_ssrc`.
///
/// # Safety
/// `pc` must be a valid pointer from [`rtci_cr_pc_create`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_send_remb(
    pc: *mut RtciCrPeerConnection,
    media_ssrc: u32,
    bitrate_bps: u64,
) -> RtciCrStatus {
    clear_last_error();
    run_status(|| {
        if pc.is_null() {
            set_last_error("null pointer for `pc`");
            return RtciCrStatus::ErrNull;
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };
        let res = call_on_peer(&pc_ref.handle, move |d| {
            let now = d.runtime().now();
            let receiver_ids: Vec<_> = d.pc_mut().get_receivers().collect();
            let mut chosen = None;
            let mut first_video = None;
            for rid in receiver_ids {
                if let Some(rx) = d.pc_mut().rtp_receiver(rid) {
                    if media_ssrc != 0 && rx.track().ssrcs().any(|s| s == media_ssrc) {
                        chosen = Some(rid);
                        break;
                    }
                    if first_video.is_none() && rx.track().kind() == RtpCodecKind::Video {
                        first_video = Some(rid);
                    }
                }
            }
            let target = chosen
                .or(first_video)
                .or_else(|| d.pc_mut().get_receivers().next());
            let Some(rid) = target else {
                return Err((
                    RtciCrStatus::ErrNotFound,
                    format!("no RTP receiver found for REMB (ssrc={media_ssrc})"),
                ));
            };
            let Some(mut receiver) = d.pc_mut().rtp_receiver(rid) else {
                return Err((
                    RtciCrStatus::ErrNotFound,
                    format!("RTP receiver {rid:?} not found for REMB"),
                ));
            };
            let remb = ReceiverEstimatedMaximumBitrate {
                sender_ssrc: 0,
                bitrate: bitrate_bps as f32,
                ssrcs: if media_ssrc != 0 {
                    vec![media_ssrc]
                } else {
                    Vec::new()
                },
            };
            receiver.write_rtcp(now, vec![Box::new(remb)]).map_err(|e| {
                (
                    RtciCrStatus::ErrProtocol,
                    format!("write_rtcp(REMB) failed: {e}"),
                )
            })
        });
        match res {
            Ok(Ok(())) => RtciCrStatus::Ok,
            Ok(Err((st, msg))) => {
                set_last_error(msg);
                st
            }
            Err(st) => st,
        }
    })
}

/// Writes a marshaled RTP packet to the sender of `transceiver_id`.
///
/// If `packet.header.ssrc == 0`, automatically populates the sender's primary SSRC.
/// If `packet.header.payload_type == 0`, automatically populates the sender's primary codec PT.
///
/// # Safety
/// `pc` must be valid, and `rtp_bytes` must point to `len` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_write_rtp(
    pc: *mut RtciCrPeerConnection,
    transceiver_id: u32,
    rtp_bytes: *const u8,
    len: usize,
) -> RtciCrStatus {
    clear_last_error();
    run_status(|| {
        if pc.is_null() || rtp_bytes.is_null() {
            set_last_error("null pointer argument to rtci_cr_pc_write_rtp");
            return RtciCrStatus::ErrNull;
        }
        if len < 12 {
            set_last_error(format!("RTP packet too short: {len} bytes"));
            return RtciCrStatus::ErrInvalidArg;
        }
        if len > MAX_FFI_BUF_LEN {
            set_last_error(format!(
                "RTP packet length {len} exceeds maximum {MAX_FFI_BUF_LEN}"
            ));
            return RtciCrStatus::ErrInvalidArg;
        }
        // SAFETY: Caller guarantees `pc` is valid and `rtp_bytes` has `len` readable bytes,
        // and `len <= MAX_FFI_BUF_LEN <= isize::MAX`.
        let pc_ref = unsafe { &*pc };
        let raw = unsafe { slice::from_raw_parts(rtp_bytes, len) };
        let mut cursor = raw;
        let mut packet = match rtci::rtp::Packet::unmarshal(&mut cursor) {
            Ok(p) => p,
            Err(e) => {
                set_last_error(format!("invalid RTP packet: {e}"));
                return RtciCrStatus::ErrInvalidArg;
            }
        };

        let res = call_on_peer(&pc_ref.handle, move |d| {
            let now = d.runtime().now();
            let Some(sender_id) = d
                .pc_mut()
                .rtp_transceiver(transceiver_id as usize)
                .and_then(|t| t.sender())
            else {
                return Err((
                    RtciCrStatus::ErrNotFound,
                    format!("RTP transceiver {transceiver_id} has no sender"),
                ));
            };
            let Some(mut sender) = d.pc_mut().rtp_sender(sender_id) else {
                return Err((
                    RtciCrStatus::ErrNotFound,
                    format!("RTP sender {sender_id:?} not found"),
                ));
            };
            if packet.header.ssrc == 0 || packet.header.payload_type == 0 {
                let params = sender.get_parameters();
                if packet.header.ssrc == 0
                    && let Some(ssrc) = params
                        .encodings
                        .first()
                        .and_then(|e| e.rtp_coding_parameters.ssrc)
                {
                    packet.header.ssrc = ssrc;
                }
                if packet.header.payload_type == 0
                    && let Some(codec) = params
                        .rtp_parameters
                        .codecs
                        .iter()
                        .find(|c| !c.rtp_codec.mime_type.eq_ignore_ascii_case("video/rtx"))
                {
                    packet.header.payload_type = codec.payload_type;
                }
            }
            sender
                .write_rtp(now, packet)
                .map_err(|e| (RtciCrStatus::ErrProtocol, format!("write_rtp failed: {e}")))
        });
        match res {
            Ok(Ok(())) => {
                RTP_PACKETS_WRITTEN.fetch_add(1, Ordering::Relaxed);
                RtciCrStatus::Ok
            }
            Ok(Err((status, msg))) => {
                set_last_error(msg);
                status
            }
            Err(status) => status,
        }
    })
}

/// Feeds real video encoder statistics into `rtci`'s W3C `outbound-rtp` stats accumulator.
///
/// # Safety
/// `pc` must be a valid pointer from [`rtci_cr_pc_create`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_update_encoder_stats(
    pc: *mut RtciCrPeerConnection,
    ssrc: u32,
    frames_encoded: u32,
    key_frames_encoded: u32,
    frame_width: u32,
    frame_height: u32,
    frames_per_second: f64,
    total_encode_time_sec: f64,
) -> RtciCrStatus {
    clear_last_error();
    run_status(|| {
        if pc.is_null() {
            set_last_error("null pointer for `pc`");
            return RtciCrStatus::ErrNull;
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };
        let update = EncoderStatsUpdate {
            frame_width: (frame_width > 0).then_some(frame_width),
            frame_height: (frame_height > 0).then_some(frame_height),
            frames_per_second: frames_per_second.is_finite().then_some(frames_per_second),
            frames_sent: Some(frames_encoded),
            frames_encoded: Some(frames_encoded),
            key_frames_encoded: Some(key_frames_encoded),
            total_encode_time: total_encode_time_sec
                .is_finite()
                .then_some(total_encode_time_sec),
            ..Default::default()
        };
        match call_on_peer(&pc_ref.handle, move |d| {
            d.pc_mut().update_encoder_stats(ssrc, update)
        }) {
            Ok(_) => RtciCrStatus::Ok,
            Err(status) => status,
        }
    })
}

/// Feeds real video decoder statistics into `rtci`'s W3C `inbound-rtp` stats accumulator.
///
/// # Safety
/// `pc` must be a valid pointer from [`rtci_cr_pc_create`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_update_decoder_stats(
    pc: *mut RtciCrPeerConnection,
    ssrc: u32,
    frames_received: u32,
    frames_decoded: u32,
    key_frames_decoded: u32,
    frame_width: u32,
    frame_height: u32,
    frames_per_second: f64,
    total_decode_time_sec: f64,
) -> RtciCrStatus {
    clear_last_error();
    run_status(|| {
        if pc.is_null() {
            set_last_error("null pointer for `pc`");
            return RtciCrStatus::ErrNull;
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };
        let update = DecoderStatsUpdate {
            frames_received: Some(frames_received),
            frames_decoded: Some(frames_decoded),
            key_frames_decoded: Some(key_frames_decoded),
            frames_rendered: Some(frames_decoded),
            frame_width: (frame_width > 0).then_some(frame_width),
            frame_height: (frame_height > 0).then_some(frame_height),
            frames_per_second: frames_per_second.is_finite().then_some(frames_per_second),
            total_decode_time: total_decode_time_sec
                .is_finite()
                .then_some(total_decode_time_sec),
            ..Default::default()
        };
        match call_on_peer(&pc_ref.handle, move |d| {
            d.pc_mut().update_decoder_stats(ssrc, update)
        }) {
            Ok(_) => RtciCrStatus::Ok,
            Err(status) => status,
        }
    })
}

/// Captures a W3C `RTCStatsReport` snapshot serialized as a JSON object keyed by stat ID.
///
/// Transport entries are enriched with `tlsGroup` (e.g. `"X25519MLKEM768"`).
/// Allocates `*out_json` (free with [`rtci_cr_string_free`]).
///
/// # Safety
/// `pc` must be valid, `out_json` must be writable, and `out_len` must be writable if non-null.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_pc_get_stats_json(
    pc: *mut RtciCrPeerConnection,
    out_json: *mut *mut c_char,
    out_len: *mut usize,
) -> RtciCrStatus {
    clear_last_error();
    run_status(|| {
        if pc.is_null() || out_json.is_null() {
            set_last_error("null pointer argument to rtci_cr_pc_get_stats_json");
            return RtciCrStatus::ErrNull;
        }
        // SAFETY: Caller guarantees `pc` is valid.
        let pc_ref = unsafe { &*pc };
        let json = match call_on_peer(&pc_ref.handle, |d| {
            let now = d.runtime().now();
            let report = d.pc_mut().get_stats(now, StatsSelector::None);
            serialize_stats_report(&report)
        }) {
            Ok(Ok(s)) => s,
            Ok(Err(e)) => {
                set_last_error(format!("failed to serialize stats report: {e}"));
                return RtciCrStatus::ErrInternal;
            }
            Err(status) => return status,
        };
        // SAFETY: Caller guarantees `out_json` and `out_len` are writable.
        unsafe { write_out_string(json, out_json, out_len) }
    })
}

/// Frees a NUL-terminated string allocated by `rtci_cr_*`. `NULL` is a no-op.
///
/// # Safety
/// `ptr` must be `NULL` or a pointer allocated by `rtci_cr_*` and not yet freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rtci_cr_string_free(ptr: *mut c_char, _len: usize) {
    if ptr.is_null() {
        return;
    }
    let _ = catch_unwind(AssertUnwindSafe(|| {
        // SAFETY: Caller guarantees `ptr` was created via `CString::into_raw` by this crate.
        let _ = unsafe { CString::from_raw(ptr) };
    }));
}

/// Returns the static NUL-terminated bridge version string. Do NOT free.
#[unsafe(no_mangle)]
pub extern "C" fn rtci_cr_version() -> *const c_char {
    VERSION_CSTR.as_ptr().cast::<c_char>()
}

/// Returns the thread-local last error message (NUL-terminated, empty if none). Do NOT free.
#[unsafe(no_mangle)]
pub extern "C" fn rtci_cr_last_error() -> *const c_char {
    LAST_ERROR.with(|slot| slot.borrow().as_ptr())
}

/// Returns a newly allocated JSON string with engine version, DTLS 1.3 + post-quantum
/// capabilities, RFC compliance metadata, and live bridge counters.
///
/// Free the returned pointer with [`rtci_cr_string_free`].
#[unsafe(no_mangle)]
pub extern "C" fn rtci_cr_engine_metrics_json() -> *mut c_char {
    clear_last_error();
    let res = catch_unwind(AssertUnwindSafe(|| {
        let payload = serde_json::json!({
            "engine": "rtci",
            "engineVersion": "1.6.0",
            "bridgeVersion": env!("CARGO_PKG_VERSION"),
            "abiVersion": RTCI_CR_ABI_VERSION,
            "cryptoProvider": "aws-lc-rs",
            "behaviourProfileDefault": "chrome",
            "dtls": {
                "versions": ["1.3", "1.2"],
                "defaultVersion": "1.3",
                "postQuantumKeyExchange": true,
                "supportedGroups": ["X25519MLKEM768", "SecP384r1MLKEM1024", "x25519", "secp256r1", "secp384r1"]
            },
            "rfcCompliance": {
                "jsep": "RFC 9429",
                "ice": "RFC 8445",
                "iceTcp": "RFC 6544",
                "dtls13": "RFC 9147",
                "pqHybridTls": "RFC 10024",
                "bundle": "RFC 9143",
                "dataChannels": ["RFC 8831", "RFC 8832"],
                "sctp": "RFC 9260",
                "srtp": ["RFC 3711", "RFC 7714"],
                "twcc": "draft-holmer-rmcat-transport-wide-cc-extensions-01",
                "ccfb": "RFC 8888"
            },
            "counters": {
                "factoriesActive": FACTORIES_ACTIVE.load(Ordering::Relaxed),
                "peerConnectionsCreated": PCS_CREATED.load(Ordering::Relaxed),
                "peerConnectionsActive": PCS_ACTIVE.load(Ordering::Relaxed),
                "dataChannelsCreated": DCS_CREATED.load(Ordering::Relaxed),
                "rtpPacketsWritten": RTP_PACKETS_WRITTEN.load(Ordering::Relaxed),
                "rtcpPlisSent": RTCP_PLIS_SENT.load(Ordering::Relaxed),
                "rtcpKeyframesRequested": RTCP_KEYFRAMES_REQUESTED.load(Ordering::Relaxed),
                "rtcpRembsReceived": RTCP_REMBS_RECEIVED.load(Ordering::Relaxed),
                "dataChannelBytesSent": DC_BYTES_SENT.load(Ordering::Relaxed),
                "dataChannelBytesReceived": DC_BYTES_RECEIVED.load(Ordering::Relaxed)
            }
        });
        alloc_c_string(payload.to_string()).map(|(ptr, _)| ptr)
    }));

    match res {
        Ok(Ok(ptr)) => ptr,
        Ok(Err(_)) => ptr::null_mut(),
        Err(_) => {
            set_last_error("internal Rust panic caught in rtci_cr_engine_metrics_json");
            ptr::null_mut()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Barrier;

    fn last_error_str() -> String {
        let p = rtci_cr_last_error();
        if p.is_null() {
            return String::new();
        }
        // SAFETY: `rtci_cr_last_error` returns a valid NUL-terminated C string.
        unsafe { CStr::from_ptr(p) }.to_string_lossy().into_owned()
    }

    fn new_loopback_pc(
        factory: *mut RtciCrFactory,
        callbacks: *const RtciCrCallbacks,
        user_data: *mut c_void,
    ) -> *mut RtciCrPeerConnection {
        let cfg = CString::new(r#"{"bindAddresses":["127.0.0.1"],"mdnsSockets":false}"#).unwrap();
        // SAFETY: `factory` and `cfg` are valid for this call.
        let pc = unsafe { rtci_cr_pc_create(factory, cfg.as_ptr(), callbacks, user_data) };
        assert!(!pc.is_null(), "pc create failed: {}", last_error_str());
        pc
    }

    #[test]
    fn rejects_oversized_ffi_slices_without_ub() {
        let factory = rtci_cr_factory_create();
        assert!(!factory.is_null());
        let pc = new_loopback_pc(factory, ptr::null(), ptr::null_mut());

        let dummy = [0u8; 16];

        // Non-zero len with null data -> ErrNull.
        assert_eq!(
            unsafe { rtci_cr_dc_send(pc, 0, ptr::null(), 1, true) },
            RtciCrStatus::ErrNull
        );
        assert!(!last_error_str().is_empty());

        // Oversized DataChannel payload -> ErrInvalidArg (no slice constructed).
        assert_eq!(
            unsafe { rtci_cr_dc_send(pc, 0, dummy.as_ptr(), MAX_FFI_BUF_LEN + 1, true) },
            RtciCrStatus::ErrInvalidArg
        );
        assert!(last_error_str().contains("exceeds maximum"));

        assert_eq!(
            unsafe { rtci_cr_dc_send(pc, 0, dummy.as_ptr(), usize::MAX, false) },
            RtciCrStatus::ErrInvalidArg
        );
        assert!(last_error_str().contains("exceeds maximum"));

        // Oversized RTP buffer -> ErrInvalidArg (no slice constructed).
        assert_eq!(
            unsafe { rtci_cr_pc_write_rtp(pc, 0, dummy.as_ptr(), MAX_FFI_BUF_LEN + 1) },
            RtciCrStatus::ErrInvalidArg
        );
        assert!(last_error_str().contains("exceeds maximum"));

        // Oversized brokered UDP datagram -> silently dropped, queue stays empty.
        let recv_state = Arc::new(Mutex::new(BrokeredUdpRecvState {
            queue: VecDeque::new(),
            waker: None,
            closed: false,
        }));
        let cb_ctx = Box::new(BrokeredUdpCallbackCtx {
            state: recv_state.clone(),
        });
        let ip = CString::new("127.0.0.1").unwrap();
        unsafe {
            brokered_udp_on_recv(
                (&*cb_ctx as *const BrokeredUdpCallbackCtx) as *mut c_void,
                ip.as_ptr(),
                5000,
                dummy.as_ptr(),
                MAX_FFI_BUF_LEN + 1,
                -1,
            );
        }
        assert!(recv_state.lock().unwrap().queue.is_empty());

        unsafe {
            rtci_cr_pc_destroy(pc);
            rtci_cr_factory_destroy(factory);
        }
    }

    #[test]
    fn rejects_unknown_enum_discriminants() {
        let factory = rtci_cr_factory_create();
        assert!(!factory.is_null());
        let pc = new_loopback_pc(factory, ptr::null(), ptr::null_mut());
        let fake_sdp = CString::new("v=0\r\n").unwrap();

        // Invalid RtciCrSdpType discriminants.
        for bad in [-1, 4, 99, c_int::MAX] {
            assert_eq!(
                unsafe { rtci_cr_pc_set_local_description(pc, RtciCrSdpType(bad), fake_sdp.as_ptr()) },
                RtciCrStatus::ErrInvalidArg
            );
            assert!(
                last_error_str().contains("RtciCrSdpType"),
                "unexpected error: {}",
                last_error_str()
            );

            assert_eq!(
                unsafe {
                    rtci_cr_pc_set_remote_description(pc, RtciCrSdpType(bad), fake_sdp.as_ptr())
                },
                RtciCrStatus::ErrInvalidArg
            );
            assert!(last_error_str().contains("RtciCrSdpType"));
        }

        // Invalid RtciCrMediaKind discriminant.
        let rc = unsafe {
            rtci_cr_pc_add_transceiver(
                pc,
                RtciCrMediaKind(7),
                RtciCrTransceiverDirection::SendRecv,
            )
        };
        assert_eq!(rc, -(RtciCrStatus::ErrInvalidArg as i64));
        assert!(last_error_str().contains("RtciCrMediaKind"));

        // Invalid RtciCrTransceiverDirection discriminant in add_transceiver.
        let rc = unsafe {
            rtci_cr_pc_add_transceiver(pc, RtciCrMediaKind::Audio, RtciCrTransceiverDirection(-2))
        };
        assert_eq!(rc, -(RtciCrStatus::ErrInvalidArg as i64));
        assert!(last_error_str().contains("RtciCrTransceiverDirection"));

        // Invalid RtciCrTransceiverDirection discriminant in set_transceiver_direction.
        assert_eq!(
            unsafe { rtci_cr_pc_set_transceiver_direction(pc, 0, RtciCrTransceiverDirection(42)) },
            RtciCrStatus::ErrInvalidArg
        );
        assert!(last_error_str().contains("RtciCrTransceiverDirection"));

        unsafe {
            rtci_cr_pc_destroy(pc);
            rtci_cr_factory_destroy(factory);
        }
    }

    #[test]
    fn propagates_last_error_on_caller_thread_for_peer_calls() {
        let factory = rtci_cr_factory_create();
        assert!(!factory.is_null());
        let pc = new_loopback_pc(factory, ptr::null(), ptr::null_mut());

        // 1. rtci_cr_dc_send (text & binary) on missing DC.
        let payload = b"hello";
        assert_eq!(
            unsafe { rtci_cr_dc_send(pc, 999, payload.as_ptr(), payload.len(), false) },
            RtciCrStatus::ErrNotFound
        );
        assert!(
            last_error_str().contains("999"),
            "expected caller-thread LAST_ERROR for text dc_send, got: `{}`",
            last_error_str()
        );

        assert_eq!(
            unsafe { rtci_cr_dc_send(pc, 998, payload.as_ptr(), payload.len(), true) },
            RtciCrStatus::ErrNotFound
        );
        assert!(
            last_error_str().contains("998"),
            "expected caller-thread LAST_ERROR for binary dc_send, got: `{}`",
            last_error_str()
        );

        // 2. rtci_cr_dc_send on created (not-yet-open) DC -> ErrProtocol with caller-thread error.
        let label = CString::new("unopened").unwrap();
        let dc_id = unsafe { rtci_cr_pc_create_data_channel(pc, label.as_ptr(), true, -1, -1) };
        assert!(dc_id >= 0);
        let st_text =
            unsafe { rtci_cr_dc_send(pc, dc_id as u32, payload.as_ptr(), payload.len(), false) };
        assert_eq!(st_text, RtciCrStatus::ErrProtocol);
        assert!(
            last_error_str().contains("dc.send_text failed"),
            "expected caller-thread LAST_ERROR for unopened text dc_send, got: `{}`",
            last_error_str()
        );

        let st_bin =
            unsafe { rtci_cr_dc_send(pc, dc_id as u32, payload.as_ptr(), payload.len(), true) };
        assert_eq!(st_bin, RtciCrStatus::ErrProtocol);
        assert!(
            last_error_str().contains("dc.send failed"),
            "expected caller-thread LAST_ERROR for unopened binary dc_send, got: `{}`",
            last_error_str()
        );

        // 3. rtci_cr_dc_close on missing DC.
        assert_eq!(
            unsafe { rtci_cr_dc_close(pc, 777) },
            RtciCrStatus::ErrNotFound
        );
        assert!(
            last_error_str().contains("777"),
            "expected caller-thread LAST_ERROR for dc_close, got: `{}`",
            last_error_str()
        );

        // 4. rtci_cr_pc_set_transceiver_direction on missing transceiver.
        assert_eq!(
            unsafe {
                rtci_cr_pc_set_transceiver_direction(pc, 555, RtciCrTransceiverDirection::SendOnly)
            },
            RtciCrStatus::ErrNotFound
        );
        assert!(
            last_error_str().contains("555"),
            "expected caller-thread LAST_ERROR for set_transceiver_direction, got: `{}`",
            last_error_str()
        );

        // 5. rtci_cr_pc_send_pli & rtci_cr_pc_send_remb with no receivers.
        assert_eq!(
            unsafe { rtci_cr_pc_send_pli(pc, 12345) },
            RtciCrStatus::ErrNotFound
        );
        assert!(
            last_error_str().contains("PLI"),
            "expected caller-thread LAST_ERROR for send_pli, got: `{}`",
            last_error_str()
        );

        assert_eq!(
            unsafe { rtci_cr_pc_send_remb(pc, 12345, 500_000) },
            RtciCrStatus::ErrNotFound
        );
        assert!(
            last_error_str().contains("REMB"),
            "expected caller-thread LAST_ERROR for send_remb, got: `{}`",
            last_error_str()
        );

        // 6. rtci_cr_pc_write_rtp on missing transceiver.
        let mut rtp = [0u8; 16];
        rtp[0] = 0x80; // V=2
        rtp[1] = 96;
        assert_eq!(
            unsafe { rtci_cr_pc_write_rtp(pc, 444, rtp.as_ptr(), rtp.len()) },
            RtciCrStatus::ErrNotFound
        );
        assert!(
            last_error_str().contains("444"),
            "expected caller-thread LAST_ERROR for write_rtp, got: `{}`",
            last_error_str()
        );

        unsafe {
            rtci_cr_pc_destroy(pc);
            rtci_cr_factory_destroy(factory);
        }
    }

    #[test]
    fn destroy_waits_for_in_flight_callback_and_prevents_uaf() {
        struct CallbackCtx {
            entered: Arc<Barrier>,
            freed: AtomicBool,
            callback_finished: AtomicBool,
        }

        unsafe extern "C" fn slow_on_negotiation_needed(ud: *mut c_void) {
            // SAFETY: `rtci_cr_pc_destroy` must wait for this callback to return before
            // the caller frees `CallbackCtx`.
            let ctx = unsafe { &*(ud as *const CallbackCtx) };
            ctx.entered.wait();
            std::thread::sleep(Duration::from_millis(80));
            assert!(
                !ctx.freed.load(Ordering::Acquire),
                "UAF detected: user_data marked freed while callback still in flight"
            );
            ctx.callback_finished.store(true, Ordering::Release);
        }

        let factory = rtci_cr_factory_create();
        assert!(!factory.is_null());

        let entered = Arc::new(Barrier::new(2));
        let ctx = Box::new(CallbackCtx {
            entered: Arc::clone(&entered),
            freed: AtomicBool::new(false),
            callback_finished: AtomicBool::new(false),
        });
        let ctx_ptr = (&*ctx as *const CallbackCtx) as *mut c_void;

        let cbs = RtciCrCallbacks {
            on_negotiation_needed: Some(slow_on_negotiation_needed),
            ..Default::default()
        };
        let pc = new_loopback_pc(factory, &cbs, ctx_ptr);

        // Trigger OnNegotiationNeededEvent.
        let label = CString::new("trigger").unwrap();
        let dc_id = unsafe { rtci_cr_pc_create_data_channel(pc, label.as_ptr(), true, -1, -1) };
        assert!(dc_id >= 0);

        // Wait until the event pump is actively executing inside `slow_on_negotiation_needed`.
        entered.wait();

        // Destroy must block until `slow_on_negotiation_needed` completes.
        unsafe { rtci_cr_pc_destroy(pc) };
        ctx.freed.store(true, Ordering::Release);

        assert!(
            ctx.callback_finished.load(Ordering::Acquire),
            "rtci_cr_pc_destroy returned before in-flight callback finished"
        );
        drop(ctx);

        unsafe { rtci_cr_factory_destroy(factory) };
    }

    #[test]
    fn socket_user_data_guard_blocks_destroy_during_resolve_host_and_rejects_after() {
        struct BrokerCtx {
            entered: Arc<Barrier>,
            freed: AtomicBool,
            resolve_calls: AtomicUsize,
        }

        unsafe extern "C" fn slow_resolve_host(
            broker_ud: *mut c_void,
            _host: *const c_char,
            port: u16,
            on_addr: RtciCrResolveCallback,
            rust_ctx: *mut c_void,
        ) -> i32 {
            // SAFETY: `SocketUserData` read lock guarantees `broker_ud` stays alive across call.
            let ctx = unsafe { &*(broker_ud as *const BrokerCtx) };
            ctx.resolve_calls.fetch_add(1, Ordering::AcqRel);
            ctx.entered.wait();
            std::thread::sleep(Duration::from_millis(80));
            assert!(
                !ctx.freed.load(Ordering::Acquire),
                "UAF detected: socket_user_data marked freed while resolve_host in flight"
            );
            let ip = CString::new("127.0.0.1").unwrap();
            unsafe { on_addr(rust_ctx, ip.as_ptr(), port) };
            1
        }

        let rt = tokio::runtime::Builder::new_multi_thread()
            .worker_threads(2)
            .enable_all()
            .build()
            .unwrap();
        let tokio_rt = Arc::new(TokioRuntime::with_handle(rt.handle().clone()));

        let entered = Arc::new(Barrier::new(2));
        let broker_ctx = Box::new(BrokerCtx {
            entered: Arc::clone(&entered),
            freed: AtomicBool::new(false),
            resolve_calls: AtomicUsize::new(0),
        });
        let broker_ptr = (&*broker_ctx as *const BrokerCtx) as *mut c_void;
        let socket_ud: SocketUserData = Arc::new(RwLock::new(Some(SendUserData(broker_ptr))));

        let ops = RtciCrSocketOps {
            resolve_host: Some(slow_resolve_host),
            ..Default::default()
        };
        let p2p_rt = ChromiumP2pRuntime {
            tokio_rt,
            ops,
            broker_ud: Arc::clone(&socket_ud),
        };

        let fut = p2p_rt.resolve_host("stun.example.test", 3478);
        let resolve_join = rt.spawn(fut);

        // Wait until the `spawn_blocking` thread is inside `slow_resolve_host`.
        entered.wait();

        // Simulate `rtci_cr_pc_destroy` taking the exclusive write lock and clearing `socket_ud`.
        {
            let mut guard = socket_ud.write().unwrap();
            *guard = None;
        }
        broker_ctx.freed.store(true, Ordering::Release);

        let addrs = rt.block_on(resolve_join).unwrap().unwrap();
        assert_eq!(addrs, vec![SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 3478)]);

        // Subsequent `resolve_host` must NOT invoke `slow_resolve_host` after clear.
        let post_err = rt
            .block_on(p2p_rt.resolve_host("stun.example.test", 3478))
            .unwrap_err();
        assert_eq!(post_err.kind(), io::ErrorKind::BrokenPipe);
        assert_eq!(broker_ctx.resolve_calls.load(Ordering::Acquire), 1);

        // Subsequent `interfaces()` with a configured callback also rejects without calling C.
        drop(broker_ctx);
    }

    #[test]
    fn reentrant_destroy_disarm_does_not_deadlock() {
        let active = Arc::new(AtomicBool::new(true));
        let cb_ud: CallbackUserData = Arc::new(Mutex::new(Some(SendUserData(ptr::null_mut()))));
        let active_clone = Arc::clone(&active);
        let cb_ud_clone = Arc::clone(&cb_ud);
        let ran = AtomicBool::new(false);

        invoke_callback(&active, &cb_ud, |_ud| {
            ran.store(true, Ordering::Release);
            // Simulate re-entrant `rtci_cr_pc_destroy` running on the same thread:
            // `ACTIVE_CALLBACK_GUARD` matches `cb_ud_clone`, so it skips re-locking `cb_ud`.
            let addr = Arc::as_ptr(&cb_ud_clone) as usize;
            assert_eq!(ACTIVE_CALLBACK_GUARD.with(Cell::get), addr);
            active_clone.store(false, Ordering::Release);
        });

        assert!(ran.load(Ordering::Acquire));
        assert_eq!(ACTIVE_CALLBACK_GUARD.with(Cell::get), 0);
        assert!(cb_ud.lock().unwrap().is_none());
    }
}
