import NetCore.Wire
import NetCore.Grpc
import NetCore.FFI

/-!
# Sans-I/O Server Protocol Engine (`NetCore/SansIoServer.lean`)

Drives `c/net_transport.c` in `external_io = 1` mode (zero sockets or syscalls inside
the protocol engine):
- HTTP/2 gRPC (`nghttp2`, unary + server-streaming + bidi-streaming)
- HTTP/1.1 fallback (with smuggling rejection and chunked decoding)
- Plaintext (`h2c`) and OpenSSL 3 memory-BIO TLS 1.3 / mTLS (`ALPN h2` + `http/1.1`,
  optional `clientCertAuth`, peer X.509 CN + `Authorization`/`token` extraction).

Plugs directly into `Uring.Daemon.LinuxReactor.SansIoTransport` via `NetCore.UringAdapter`
or into deterministic in-memory loopback tests.
-/

namespace NetCore

open NetCore.Wire NetCore.Grpc NetCore.FFI

/-- TLS / mTLS configuration for `SansIoServer` and `PortableServer`. -/
structure TlsServerConfig where
  /-- Server certificate chain PEM path. -/
  certFile : String
  /-- Server private key PEM path. -/
  keyFile : String
  /-- Trusted CA certificate PEM path (required when `clientCertAuth = true`). -/
  caFile : String := ""
  /-- Require and verify a client X.509 certificate (mTLS). -/
  clientCertAuth : Bool := false
  /-- Enforce TLS 1.3 minimum (`true`, default) or allow TLS 1.2+ (`false`). -/
  minTls13 : Bool := true
  deriving DecidableEq, Repr

/-- Resource limits enforced by the C transport engine. -/
structure ServerLimits where
  /-- Maximum concurrent client connections (default 1024). -/
  maxConnections : UInt32 := 1024
  /-- Maximum gRPC message payload size in bytes (default 16 MiB). -/
  maxGrpcFrameBytes : UInt32 := 16 * 1024 * 1024
  deriving DecidableEq, Repr

/-- Sans-I/O (`external_io = 1`) HTTP/2 gRPC + HTTP/1.1 + OpenSSL memory-BIO server engine. -/
structure SansIoServer where
  /-- Underlying `External` C server handle. -/
  raw : RawServer

namespace SansIoServer

/-- Decode the current event slot on `raw` given its raw event code (`0..5`). -/
def readEventOfCode (raw : RawServer) (code : UInt8) : IO ServerEvent :=
  match EventKind.ofUInt8 code with
  | .none => return .timeout
  | .httpRequest => do
    let id ← raw.evId
    let method ← raw.evMethod
    let path ← raw.evPath
    let token ← raw.evToken
    let cn ← raw.evCn
    let body ← raw.evPayload
    return .httpRequest id method path token cn body
  | .grpcMessage => do
    let sid ← raw.evId
    let methodPath ← raw.evMethod
    let token ← raw.evToken
    let cn ← raw.evCn
    let payload ← raw.evPayload
    return .grpcMessage sid methodPath token cn payload
  | .grpcStreamClosed => do
    let sid ← raw.evId
    return .grpcStreamClosed sid
  | .watchFdReady => return .watchFdReady
  | .shutdown => return .shutdown

/-- Start a new sans-I/O protocol engine (optional TLS 1.3 / mTLS). -/
def start (tls : Option TlsServerConfig := none) (limits : ServerLimits := {}) : IO SansIoServer := do
  let (cert, key, ca, auth, tls13) := match tls with
    | some t => (t.certFile, t.keyFile, t.caFile,
                 if t.clientCertAuth then (1 : UInt8) else 0,
                 if t.minTls13 then (1 : UInt8) else 0)
    | none => ("", "", "", 0, 1)
  let raw ← RawServer.startSansIo cert key ca auth tls13 limits.maxConnections limits.maxGrpcFrameBytes
  return { raw }

/-- Tear down the sans-I/O engine and release all connections, OpenSSL contexts, and buffers
(idempotent / double-close safe). -/
def stop (srv : SansIoServer) : IO Unit :=
  srv.raw.stop

/-- Register a newly accepted external connection (with caller-owned `fd`); returns its `connId`. -/
def connOpen (srv : SansIoServer) (fd : Int32 := -1) : IO UInt64 :=
  srv.raw.connOpen fd.toUInt32

/-- Feed raw wire bytes received from the external socket (empty `ByteArray` signals EOF). -/
def connFeed (srv : SansIoServer) (connId : UInt64) (data : ByteArray) : IO Unit :=
  srv.raw.connFeed connId data

/-- Drain up to `maxBytes` of encoded outbound wire bytes ready to transmit on the socket. -/
def connTakeOut (srv : SansIoServer) (connId : UInt64) (maxBytes : UInt32 := 65536) : IO ByteArray :=
  srv.raw.connTakeOut connId maxBytes

/-- Return `true` once the protocol engine has finished flushing and wants the connection closed. -/
def connShouldClose (srv : SansIoServer) (connId : UInt64) : IO Bool :=
  return (← srv.raw.connShouldClose connId) != 0

/-- Notify the protocol engine that `connId` has been closed (emits `grpcStreamClosed` for open streams). -/
def connClose (srv : SansIoServer) (connId : UInt64) : IO Unit :=
  srv.raw.connClose connId

/-- Pop the next raw event code (`0` = empty, `1` = HTTP, `2` = gRPC msg, `3` = gRPC stream closed). -/
def popEventCode (srv : SansIoServer) : IO UInt8 :=
  srv.raw.popEvent

/-- Pop and materialize the next `ServerEvent` (`ServerEvent.timeout` if queue is empty). -/
def popEvent (srv : SansIoServer) : IO ServerEvent := do
  let code ← srv.raw.popEvent
  readEventOfCode srv.raw code

/-- Read the event currently latched by a prior `popEventCode` call. -/
def readCurrentEvent (srv : SansIoServer) (code : UInt8) : IO ServerEvent :=
  readEventOfCode srv.raw code

/-- Send raw formatted HTTP/1.1 response bytes on `connId` (also handles bit-63 tagged HTTP/2 streams). -/
def sendHttp1Raw (srv : SansIoServer) (connId : UInt64) (rawHttp : ByteArray)
    (closeAfter : Bool := true) : IO Unit :=
  srv.raw.sendHttp1 connId rawHttp (if closeAfter then 1 else 0)

/-- Format and send a structured `HttpResponse` on `connId`. -/
def sendHttp1 (srv : SansIoServer) (connId : UInt64) (resp : HttpResponse) : IO Unit :=
  srv.sendHttp1Raw connId (formatHttp1Response resp) (!resp.keepAlive)

/-- Send one gRPC response payload on `streamId` (auto-submits HTTP/2 200 response headers on first send). -/
def grpcSendMsg (srv : SansIoServer) (streamId : UInt64) (payload : ByteArray) : IO Unit :=
  srv.raw.grpcSendMsg streamId payload

/-- Close a gRPC stream with canonical `GrpcStatus` and optional UTF-8 status message
(Trailers-Only when called before any `grpcSendMsg`). -/
def grpcClose (srv : SansIoServer) (streamId : UInt64) (status : GrpcStatus := .ok)
    (message : String := "") : IO Unit :=
  srv.raw.grpcClose streamId status.toCode message

/-- Close a gRPC stream with a raw `UInt32` status code and optional message. -/
def grpcCloseCode (srv : SansIoServer) (streamId : UInt64) (statusCode : UInt32)
    (message : String := "") : IO Unit :=
  srv.raw.grpcClose streamId statusCode message

end SansIoServer

end NetCore
