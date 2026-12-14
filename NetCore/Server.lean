import NetCore.PortableServer
import NetCore.UringAdapter

/-!
# Unified Server Facade (`NetCore/Server.lean`)

Provides a single `Server` handle allowing daemons (`lean-etcd`, `linera-rt`) to
switch seamlessly between:
- The portable cross-platform `kqueue`/`epoll` reactor (`Server.ofPortable`), and
- An external Linux `io_uring` reactor (`Uring.Daemon.LinuxReactor.LinuxReactorDriver`)
  driving a `NetCore.SansIoServer` (`Server.ofExternal`).
-/

namespace NetCore

open NetCore.Wire NetCore.Grpc NetCore.FFI

/-- External reactor driver callbacks paired with a `SansIoServer` (e.g. wrapping
`Uring.Daemon.LinuxReactor.LinuxReactorDriver`). -/
structure ExternalReactor where
  /-- Underlying sans-I/O protocol engine. -/
  sansIo      : SansIoServer
  /-- Bound local TCP port (`0` if N/A). -/
  boundPort   : UInt16
  /-- Run one external reactor tick, returning raw event code (`0..5`). -/
  pollCode    : UInt32 → IO UInt8
  /-- Flush any buffered outbound wire bytes to the external reactor. -/
  flushOut    : IO Unit := pure ()
  /-- Close the external reactor (which also stops `sansIo`). -/
  closeDriver : IO Unit

/-- Unified server handle abstracting portable `kqueue`/`epoll` vs. external `io_uring` drivers. -/
inductive Server where
  | portable (srv : PortableServer)
  | external (ext : ExternalReactor)

namespace Server

/-- Start a portable `kqueue`/`epoll` server and wrap it as a unified `Server`. -/
def startPortable (cfg : BindConfig) : IO Server :=
  .portable <$> PortableServer.start cfg

/-- Wrap an already-started `PortableServer`. -/
def ofPortable (srv : PortableServer) : Server :=
  .portable srv

/-- Wrap an external reactor (such as `Uring.Daemon.LinuxReactor`) driving a `SansIoServer`. -/
def ofExternal (ext : ExternalReactor) : Server :=
  .external ext

/-- Underlying `RawServer` handle (shared by portable and sans-I/O modes). -/
def raw : Server → RawServer
  | .portable s => s.raw
  | .external e => e.sansIo.raw

/-- Resolved bound TCP port (`0` for Unix domain sockets). -/
def boundPort : Server → UInt16
  | .portable s => s.boundPort
  | .external e => e.boundPort

/-- Poll up to `timeoutMs` milliseconds and return the raw event code (`0..5`). -/
def pollCode (srv : Server) (timeoutMs : UInt32) : IO UInt8 :=
  match srv with
  | .portable s => s.pollCode timeoutMs
  | .external e => e.pollCode timeoutMs

/-- Poll up to `timeoutMs` milliseconds and materialize the next `ServerEvent`. -/
def poll (srv : Server) (timeoutMs : UInt32) : IO ServerEvent := do
  let code ← srv.pollCode timeoutMs
  SansIoServer.readEventOfCode srv.raw code

/-- Pop any already-queued event without blocking in the kernel. -/
def popEvent (srv : Server) : IO ServerEvent := do
  let code ← srv.raw.popEvent
  SansIoServer.readEventOfCode srv.raw code

/-- Flush outbound wire bytes when backed by an external reactor (no-op for portable). -/
def flushOutbound : Server → IO Unit
  | .portable _ => pure ()
  | .external e => e.flushOut

/-- Send raw formatted HTTP/1.1 response bytes on `connId` (also handles HTTP/2 streams).
Set `flush := false` to batch multiple responses and call `srv.flushOutbound` once per tick. -/
def sendHttp1Raw (srv : Server) (connId : UInt64) (rawHttp : ByteArray)
    (closeAfter : Bool := true) (flush : Bool := true) : IO Unit := do
  srv.raw.sendHttp1 connId rawHttp (if closeAfter then 1 else 0)
  if flush then srv.flushOutbound

/-- Format and send a structured `HttpResponse` on `connId`. -/
def sendHttp1 (srv : Server) (connId : UInt64) (resp : HttpResponse)
    (flush : Bool := true) : IO Unit :=
  srv.sendHttp1Raw connId (formatHttp1Response resp) (!resp.keepAlive) flush

/-- Send one gRPC response payload on `streamId`.
Set `flush := false` when batching multiple messages or pairing with `grpcClose` before a single
`srv.flushOutbound` call. -/
def grpcSendMsg (srv : Server) (streamId : UInt64) (payload : ByteArray)
    (flush : Bool := true) : IO Unit := do
  srv.raw.grpcSendMsg streamId payload
  if flush then srv.flushOutbound

/-- Close a gRPC stream with canonical `GrpcStatus` and optional status message. -/
def grpcClose (srv : Server) (streamId : UInt64) (status : GrpcStatus := .ok)
    (message : String := "") (flush : Bool := true) : IO Unit := do
  srv.raw.grpcClose streamId status.toCode message
  if flush then srv.flushOutbound

/-- Close a gRPC stream with a raw `UInt32` status code and optional status message. -/
def grpcCloseCode (srv : Server) (streamId : UInt64) (statusCode : UInt32)
    (message : String := "") (flush : Bool := true) : IO Unit := do
  srv.raw.grpcClose streamId statusCode message
  if flush then srv.flushOutbound

/-- Send a unary gRPC response payload followed by closing trailers with a single outbound flush
(coalesces the DATA + trailers frames into one `IORING_OP_SEND` SQE / write). -/
def sendGrpcUnary (srv : Server) (streamId : UInt64) (payload : ByteArray)
    (status : GrpcStatus := .ok) (message : String := "")
    (flush : Bool := true) : IO Unit := do
  srv.raw.grpcSendMsg streamId payload
  srv.raw.grpcClose streamId status.toCode message
  if flush then srv.flushOutbound

/-- Cleanly stop the server (idempotent / double-close safe). -/
def stop : Server → IO Unit
  | .portable s => s.stop
  | .external e => e.closeDriver

end Server

end NetCore
