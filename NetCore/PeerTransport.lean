import NetCore.Wire
import NetCore.FFI

/-!
# Persistent Pooled Peer Transport (`NetCore/PeerTransport.lean`)

High-performance persistent TCP + OpenSSL 3 TLS 1.3 / mTLS framed peer transport
backed by `c/net_peer.c`:
- Wire frame format: `[fromId:8 BE][payloadLen:4 BE][payload]` (matches `NetCore.Wire.PeerFrame`).
- Outbound connection pool (`TCP_NODELAY`, coalesced `sendmsg`/`writev`, bounded frame sizes,
  automatic single reconnect on broken pooled socket, backoff window for dead peers).
- Dual wakeup integration:
  - `PeerTransport.pollFd`: returns the `kqueue` (macOS) / `epoll` (Linux) fd monitoring the
    peer listener and all accepted inbound peer sockets — plug directly into
    `NetCore.PortableServer.watchFd`.
  - `PeerTransport.wakeFd?`: when started with `useEventFdWakeup := true` on Linux, returns
    `some efd` where `efd` is a genuine Linux `eventfd(2)` (8-byte readable counter) driven
    by a zero-busy-spin watcher thread with a rearm handshake — plug directly into
    `Uring.Daemon.LinuxReactor.openStrict (wakeFd? := ...)`. (Returns `none` on macOS or
    when `useEventFdWakeup := false`.)
-/

namespace NetCore

open NetCore.Wire NetCore.FFI

/-- Mutual TLS / TLS 1.3 configuration for `PeerTransport`.
**Fail-closed requirement:** `caFile` MUST be non-empty when peer TLS is enabled so outbound
certificate verification (`SSL_VERIFY_PEER`) is never silently skipped. -/
structure PeerTlsConfig where
  /-- Node certificate chain PEM file (used for both server accept and outbound client dial). -/
  certFile : String
  /-- Node private key PEM file. -/
  keyFile : String
  /-- Trusted CA certificate PEM file (required when peer TLS is enabled; fails closed if empty). -/
  caFile : String := ""
  /-- Require and verify peer client certificates on inbound connections (mTLS). -/
  clientCertAuth : Bool := true
  /-- Verify peer certificate hostname / IP SAN on outbound connections (`SSL_set1_host` /
  `X509_VERIFY_PARAM_set1_ip_asc`, default `true`). Set `false` only when a private cluster CA
  issues shared node certificates without per-host SANs. -/
  verifyPeerHost : Bool := true
  deriving DecidableEq, Repr

/-- Configuration for `PeerTransport.start`. -/
structure PeerConfig where
  /-- Bind host (`"0.0.0.0"`, `"127.0.0.1"`, `"::1"`, `"::"`, etc.). -/
  host : String := "127.0.0.1"
  /-- TCP bind port (`0` picks an OS-assigned ephemeral port, exposed in `boundPort`). -/
  port : UInt16 := 0
  /-- Optional TLS 1.3 / mTLS configuration. -/
  tls : Option PeerTlsConfig := none
  /-- Maximum allowed payload size per frame (default 32 MiB, enforced on both TX and RX). -/
  maxFrameBytes : UInt32 := 32 * 1024 * 1024
  /-- Enable Linux `eventfd(2)` wakeup bridge so `wakeFd?` returns a readable `eventfd`
  compatible with `Uring.Daemon.LinuxReactor.openStrict (wakeFd? := ...)`.
  Leave `false` when using `PortableServer.watchFd` (which polls `pollFd` directly with 0 threads). -/
  useEventFdWakeup : Bool := false
  deriving DecidableEq, Repr

/-- Persistent pooled framed TCP/TLS peer transport handle. -/
structure PeerTransport where
  /-- Underlying `External` C handle. -/
  raw : RawPeer
  /-- Resolved bound local TCP port. -/
  boundPort : UInt16

namespace PeerTransport

/-- Start a persistent pooled peer transport listener on `cfg`. -/
def start (cfg : PeerConfig := {}) : IO PeerTransport := do
  let (cert, key, ca, auth, verifyHost) := match cfg.tls with
    | some t => (t.certFile, t.keyFile, t.caFile,
                 if t.clientCertAuth then (1 : UInt8) else 0,
                 if t.verifyPeerHost then (1 : UInt8) else 0)
    | none => ("", "", "", 0, 1)
  let raw ← RawPeer.start cfg.host cfg.port cert key ca auth verifyHost
    cfg.maxFrameBytes (if cfg.useEventFdWakeup then 1 else 0)
  let boundPort ← raw.boundPort
  return { raw, boundPort }

/-- Stop the peer transport, closing all inbound/outbound sockets, TLS contexts,
and any Linux eventfd wakeup watcher thread (idempotent / double-close safe). -/
def stop (pt : PeerTransport) : IO Unit :=
  pt.raw.stop

/-- Pollable `kqueue` (macOS) / `epoll` (Linux) fd monitoring the peer listener and all
accepted inbound peer sockets. Plug this into `PortableServer.watchFd`.
**Note:** On Linux this is an `epoll` fd (NOT an `eventfd`); for `Uring.Daemon.LinuxReactor`,
set `PeerConfig.useEventFdWakeup := true` and use `wakeFd?` instead. -/
def pollFd (pt : PeerTransport) : IO Int32 := do
  let bits ← pt.raw.pollFdBits
  return Int32.ofBitVec bits.toBitVec

/-- Optional Linux `eventfd(2)` (8-byte counter readable via `IORING_OP_READ`) enabled when
`PeerConfig.useEventFdWakeup = true` on Linux. Plug directly into
`Uring.Daemon.LinuxReactor.openStrict (wakeFd? := ← pt.wakeFd?)`.
Returns `none` on macOS or when `useEventFdWakeup = false`. -/
def wakeFd? (pt : PeerTransport) : IO (Option Int32) := do
  let bits ← pt.raw.wakeFdBits
  let fd := Int32.ofBitVec bits.toBitVec
  return if fd ≥ 0 then some fd else none

/-- Non-blocking poll for at most one complete framed message from any peer connection.
Returns `some ⟨fromId, payload⟩` if a frame is ready, or `none` when all ready frames
have been drained (which also re-arms the Linux `eventfd` wakeup bridge if enabled). -/
def poll (pt : PeerTransport) : IO (Option PeerFrame) := do
  let ready ← pt.raw.poll
  if ready == 0 then
    return none
  let fromId ← pt.raw.lastFrom
  let payload ← pt.raw.lastPayload
  return some { fromId, payload }

/-- Send one framed peer message `[fromId:8 BE][len:4 BE][payload]` over the persistent
pooled `TCP_NODELAY` connection to `(host, port)`.
Outbound TCP connect, TLS 1.3 / mTLS handshakes, and queued flushes are completely non-blocking
and driven by `PeerTransport.poll` (woken via `pollFd` / Linux `wakeFd?`), avoiding reactor-thread
stalls when a peer dies. Established sockets with empty queues transmit immediately via a
zero-copy coalesced `sendmsg`/`SSL_write` fast path.
Returns `true` if transmitted or accepted into the bounded outbound queue, `false` if rejected
(oversized frame, queue full, invalid address, or peer currently in reconnect backoff). -/
def sendPooled (pt : PeerTransport) (host : String) (port : UInt16)
    (fromId : UInt64) (payload : ByteArray) : IO Bool := do
  let ok ← pt.raw.sendPooled host port fromId payload
  return ok != 0

end PeerTransport

end NetCore
