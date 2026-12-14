import NetCore.SansIoServer

/-!
# Portable `kqueue`/`epoll` Server Reactor (`NetCore/PortableServer.lean`)

Cross-platform single-threaded event loop over `c/net_transport.c`:
- `kqueue` on macOS/BSD, `epoll` on Linux.
- Multiplexes HTTP/2 gRPC (`h2c` and TLS ALPN `h2`), HTTP/1.1, TLS 1.3 / mTLS,
  and Unix domain sockets (`unix://`) on one listener.
- Supports `watchFd` / `unwatchFd` (for waking on `PeerTransport.pollFd` or pipes).
- Multi-thread-safe `SIGINT`/`SIGTERM` wakeup via an async-signal-safe `sigaction`
  self-pipe registered directly in `kqueue`/`epoll`.
-/

namespace NetCore

open NetCore.Wire NetCore.Grpc NetCore.FFI

/-- Listener bind target for `PortableServer.start`. -/
structure BindConfig where
  /-- IPv4 or IPv6 bind host (`"127.0.0.1"`, `"0.0.0.0"`, `"::1"`, `"::"`; ignored when `unixPath` is non-empty). -/
  host : String := "127.0.0.1"
  /-- TCP port (`0` selects an OS-assigned ephemeral port, queryable via `boundPort`). -/
  port : UInt16 := 0
  /-- Optional Unix domain socket path (`AF_UNIX`); overrides `host`/`port` when non-empty. -/
  unixPath : String := ""
  /-- Optional TLS 1.3 / mTLS server configuration. -/
  tls : Option TlsServerConfig := none
  /-- Connection and frame size limits. -/
  limits : ServerLimits := {}
  deriving DecidableEq, Repr

/-- Build a `BindConfig` from a URL (`http://host:port`, `https://host:port`, `unix://path`). -/
def BindConfig.ofUrl (url : String) (tls : Option TlsServerConfig := none)
    (limits : ServerLimits := {}) : Except String BindConfig := do
  match ← parseEndpoint url with
  | .tcp host port _ => return { host, port, unixPath := "", tls, limits }
  | .unix path _ => return { host := "", port := 0, unixPath := path, tls, limits }

/-- Portable `kqueue` (macOS) / `epoll` (Linux) HTTP/2 gRPC + HTTP/1.1 + TLS/mTLS server. -/
structure PortableServer where
  /-- Underlying `External` C server handle. -/
  raw : RawServer
  /-- Resolved bound TCP port (`0` for Unix domain sockets). -/
  boundPort : UInt16

namespace PortableServer

/-- Start listening on `cfg` (`TCP` or `AF_UNIX`, plaintext or TLS 1.3 / mTLS). -/
def start (cfg : BindConfig) : IO PortableServer := do
  let (cert, key, ca, auth, tls13) := match cfg.tls with
    | some t => (t.certFile, t.keyFile, t.caFile,
                 if t.clientCertAuth then (1 : UInt8) else 0,
                 if t.minTls13 then (1 : UInt8) else 0)
    | none => ("", "", "", 0, 1)
  let raw ← RawServer.start cfg.host cfg.port cfg.unixPath cert key ca auth tls13
    cfg.limits.maxConnections cfg.limits.maxGrpcFrameBytes
  let boundPort ← raw.boundPort
  return { raw, boundPort }

/-- Stop the portable server, closing all client sockets, listener, signal pipe, and TLS state
(idempotent / double-close safe). -/
def stop (srv : PortableServer) : IO Unit :=
  srv.raw.stop

/-- Register an external readable fd (e.g. `PeerTransport.pollFd`) into `kqueue`/`epoll`.
When readable, `poll` returns `ServerEvent.watchFdReady` (code `4`). -/
def watchFd (srv : PortableServer) (fd : Int32) : IO Unit :=
  srv.raw.watchFd fd.toUInt32

/-- Remove a previously registered external fd from `kqueue`/`epoll`. -/
def unwatchFd (srv : PortableServer) (fd : Int32) : IO Unit :=
  srv.raw.unwatchFd fd.toUInt32

/-- Poll up to `timeoutMs` milliseconds, returning raw event code (`0..5`). -/
def pollCode (srv : PortableServer) (timeoutMs : UInt32) : IO UInt8 :=
  srv.raw.poll timeoutMs

/-- Pop any already-queued event code (`0..5`) without blocking in the kernel. -/
def popEventCode (srv : PortableServer) : IO UInt8 :=
  srv.raw.popEvent

/-- Read the `ServerEvent` currently latched by `pollCode` / `popEventCode`. -/
def readCurrentEvent (srv : PortableServer) (code : UInt8) : IO ServerEvent :=
  SansIoServer.readEventOfCode srv.raw code

/-- Poll up to `timeoutMs` milliseconds and materialize the next `ServerEvent`. -/
def poll (srv : PortableServer) (timeoutMs : UInt32) : IO ServerEvent := do
  let code ← srv.raw.poll timeoutMs
  SansIoServer.readEventOfCode srv.raw code

/-- Send raw formatted HTTP/1.1 response bytes on `connId` (also handles bit-63 tagged HTTP/2 streams). -/
def sendHttp1Raw (srv : PortableServer) (connId : UInt64) (rawHttp : ByteArray)
    (closeAfter : Bool := true) : IO Unit :=
  srv.raw.sendHttp1 connId rawHttp (if closeAfter then 1 else 0)

/-- Format and send a structured `HttpResponse` on `connId`. -/
def sendHttp1 (srv : PortableServer) (connId : UInt64) (resp : HttpResponse) : IO Unit :=
  srv.sendHttp1Raw connId (formatHttp1Response resp) (!resp.keepAlive)

/-- Send one gRPC response message on `streamId`. -/
def grpcSendMsg (srv : PortableServer) (streamId : UInt64) (payload : ByteArray) : IO Unit :=
  srv.raw.grpcSendMsg streamId payload

/-- Close a gRPC stream with canonical `GrpcStatus` and optional UTF-8 status message. -/
def grpcClose (srv : PortableServer) (streamId : UInt64) (status : GrpcStatus := .ok)
    (message : String := "") : IO Unit :=
  srv.raw.grpcClose streamId status.toCode message

/-- Close a gRPC stream with a raw `UInt32` status code and optional message. -/
def grpcCloseCode (srv : PortableServer) (streamId : UInt64) (statusCode : UInt32)
    (message : String := "") : IO Unit :=
  srv.raw.grpcClose streamId statusCode message

end PortableServer

end NetCore
