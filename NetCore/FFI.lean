/-!
# Audited C FFI Bindings (`NetCore/FFI.lean`)

Layer 4 `@[extern "lean_net_*"]` bindings and opaque Lean `External` handle types
for `c/net_transport.c`, `c/net_peer.c`, and `c/net_client.c`.

Every C handle (`RawServer`, `RawPeer`, `RawClient`) is backed by a registered
`lean_external_class` with an explicit closed guard and GC finalizer (double-close
safe, zero use-after-free).

**Boundary rule:** NEVER imported by `NetCoreSpec` or `NetCore.Spec.*` (enforced by
Gate 3 of `Audit.lean`). Zero `Lean.*` imports.
-/

namespace NetCore.FFI

/-! ## Opaque External Handle Types -/

private opaque RawServerPointed : NonemptyType

/-- Opaque Lean external handle wrapping `NetServer *` (`c/net_transport.c`). -/
def RawServer : Type := RawServerPointed.type

instance : Nonempty RawServer := RawServerPointed.property

private opaque RawPeerPointed : NonemptyType

/-- Opaque Lean external handle wrapping `NetPeer *` (`c/net_peer.c`). -/
def RawPeer : Type := RawPeerPointed.type

instance : Nonempty RawPeer := RawPeerPointed.property

private opaque RawClientPointed : NonemptyType

/-- Opaque Lean external handle wrapping `NetClient *` (`c/net_client.c`). -/
def RawClient : Type := RawClientPointed.type

instance : Nonempty RawClient := RawClientPointed.property

private opaque RawHttpSessionPointed : NonemptyType

/-- Opaque Lean external handle wrapping persistent keep-alive `NetHttpSession *` (`c/net_client.c`). -/
def RawHttpSession : Type := RawHttpSessionPointed.type

instance : Nonempty RawHttpSession := RawHttpSessionPointed.property

/-! ## Server Transport FFI (`c/net_transport.c`) -/

namespace RawServer

@[extern "lean_net_transport_start"]
opaque start (host : @& String) (port : UInt16) (unixPath : @& String)
    (certFile : @& String) (keyFile : @& String) (caFile : @& String)
    (clientCertAuth : UInt8) (minTls13 : UInt8)
    (maxConns : UInt32) (maxGrpcFrame : UInt32) : IO RawServer

@[extern "lean_net_transport_start_sansio"]
opaque startSansIo (certFile : @& String) (keyFile : @& String) (caFile : @& String)
    (clientCertAuth : UInt8) (minTls13 : UInt8)
    (maxConns : UInt32) (maxGrpcFrame : UInt32) : IO RawServer

@[extern "lean_net_transport_stop"]
opaque stop (srv : @& RawServer) : IO Unit

@[extern "lean_net_transport_bound_port"]
opaque boundPort (srv : @& RawServer) : IO UInt16

@[extern "lean_net_transport_watch_fd"]
opaque watchFd (srv : @& RawServer) (fdBits : UInt32) : IO Unit

@[extern "lean_net_transport_unwatch_fd"]
opaque unwatchFd (srv : @& RawServer) (fdBits : UInt32) : IO Unit

@[extern "lean_net_transport_poll"]
opaque poll (srv : @& RawServer) (timeoutMs : UInt32) : IO UInt8

@[extern "lean_net_transport_pop_event"]
opaque popEvent (srv : @& RawServer) : IO UInt8

@[extern "lean_net_transport_ev_id"]
opaque evId (srv : @& RawServer) : IO UInt64

@[extern "lean_net_transport_ev_method"]
opaque evMethod (srv : @& RawServer) : IO String

@[extern "lean_net_transport_ev_path"]
opaque evPath (srv : @& RawServer) : IO String

@[extern "lean_net_transport_ev_token"]
opaque evToken (srv : @& RawServer) : IO String

@[extern "lean_net_transport_ev_cn"]
opaque evCn (srv : @& RawServer) : IO String

@[extern "lean_net_transport_ev_payload"]
opaque evPayload (srv : @& RawServer) : IO ByteArray

@[extern "lean_net_transport_send_http1"]
opaque sendHttp1 (srv : @& RawServer) (connId : UInt64) (rawHttp : @& ByteArray)
    (closeAfter : UInt8) : IO Unit

@[extern "lean_net_transport_grpc_send_msg"]
opaque grpcSendMsg (srv : @& RawServer) (globalStreamId : UInt64)
    (payload : @& ByteArray) : IO Unit

@[extern "lean_net_transport_grpc_close"]
opaque grpcClose (srv : @& RawServer) (globalStreamId : UInt64)
    (grpcStatus : UInt32) (grpcMessage : @& String) : IO Unit

@[extern "lean_net_transport_conn_open"]
opaque connOpen (srv : @& RawServer) (fdBits : UInt32) : IO UInt64

@[extern "lean_net_transport_conn_feed"]
opaque connFeed (srv : @& RawServer) (connId : UInt64) (data : @& ByteArray) : IO Unit

@[extern "lean_net_transport_conn_take_out"]
opaque connTakeOut (srv : @& RawServer) (connId : UInt64) (maxBytes : UInt32) : IO ByteArray

@[extern "lean_net_transport_conn_should_close"]
opaque connShouldClose (srv : @& RawServer) (connId : UInt64) : IO UInt8

@[extern "lean_net_transport_conn_close"]
opaque connClose (srv : @& RawServer) (connId : UInt64) : IO Unit

end RawServer

/-! ## Persistent Pooled Peer Transport FFI (`c/net_peer.c`) -/

namespace RawPeer

@[extern "lean_net_peer_start"]
opaque start (host : @& String) (port : UInt16)
    (certFile : @& String) (keyFile : @& String) (caFile : @& String)
    (clientCertAuth : UInt8) (verifyPeerHost : UInt8) (maxFrameBytes : UInt32)
    (useEventFdWakeup : UInt8) : IO RawPeer

@[extern "lean_net_peer_stop"]
opaque stop (peer : @& RawPeer) : IO Unit

@[extern "lean_net_peer_bound_port"]
opaque boundPort (peer : @& RawPeer) : IO UInt16

@[extern "lean_net_peer_poll_fd"]
opaque pollFdBits (peer : @& RawPeer) : IO UInt32

@[extern "lean_net_peer_wake_fd"]
opaque wakeFdBits (peer : @& RawPeer) : IO UInt32

@[extern "lean_net_peer_poll"]
opaque poll (peer : @& RawPeer) : IO UInt8

@[extern "lean_net_peer_last_from"]
opaque lastFrom (peer : @& RawPeer) : IO UInt64

@[extern "lean_net_peer_last_payload"]
opaque lastPayload (peer : @& RawPeer) : IO ByteArray

@[extern "lean_net_peer_send_pooled"]
opaque sendPooled (peer : @& RawPeer) (host : @& String) (port : UInt16)
    (fromId : UInt64) (payload : @& ByteArray) : IO UInt8

end RawPeer

/-! ## Native HTTP/2 gRPC + HTTP/1.1 Client FFI (`c/net_client.c`) -/

namespace RawClient

@[extern "lean_net_client_connect"]
opaque connect (host : @& String) (port : UInt16) (unixPath : @& String)
    (useTls : UInt8) (caFile : @& String) (certFile : @& String) (keyFile : @& String)
    (serverName : @& String) (verifyPeer : UInt8) (minTls13 : UInt8)
    (connectTimeoutMs : UInt32) (ioTimeoutMs : UInt32) (maxMsgBytes : UInt32) : IO RawClient

@[extern "lean_net_client_close"]
opaque close (cli : @& RawClient) : IO Unit

@[extern "lean_net_client_stream_open"]
opaque streamOpen (cli : @& RawClient) (methodPath : @& String)
    (hdrNames : @& Array String) (hdrVals : @& Array String) : IO UInt32

@[extern "lean_net_client_stream_send"]
opaque streamSend (cli : @& RawClient) (streamIdBits : UInt32) (payload : @& ByteArray) : IO Unit

@[extern "lean_net_client_stream_half_close"]
opaque streamHalfClose (cli : @& RawClient) (streamIdBits : UInt32) : IO Unit

@[extern "lean_net_client_stream_cancel"]
opaque streamCancel (cli : @& RawClient) (streamIdBits : UInt32) : IO Unit

@[extern "lean_net_client_stream_recv"]
opaque streamRecv (cli : @& RawClient) (streamIdBits : UInt32) (timeoutMs : UInt32) : IO UInt8

@[extern "lean_net_client_ev_payload"]
opaque evPayload (cli : @& RawClient) : IO ByteArray

@[extern "lean_net_client_ev_grpc_status"]
opaque evGrpcStatus (cli : @& RawClient) : IO UInt32

@[extern "lean_net_client_ev_grpc_message"]
opaque evGrpcMessage (cli : @& RawClient) : IO String

@[extern "lean_net_http1_request"]
opaque http1Request (host : @& String) (port : UInt16) (unixPath : @& String)
    (useTls : UInt8) (caFile : @& String) (certFile : @& String) (keyFile : @& String)
    (serverName : @& String) (verifyPeer : UInt8) (minTls13 : UInt8)
    (method : @& String) (path : @& String)
    (hdrNames : @& Array String) (hdrVals : @& Array String)
    (body : @& ByteArray) (timeoutMs : UInt32) (maxRespBytes : UInt32) : IO ByteArray

end RawClient

namespace RawHttpSession

@[extern "lean_net_http1_session_new"]
opaque create (host : @& String) (port : UInt16) (unixPath : @& String)
    (useTls : UInt8) (caFile : @& String) (certFile : @& String) (keyFile : @& String)
    (serverName : @& String) (verifyPeer : UInt8) (minTls13 : UInt8)
    (connectTimeoutMs : UInt32) (ioTimeoutMs : UInt32) (maxRespBytes : UInt32) :
    IO RawHttpSession

@[extern "lean_net_http1_session_request"]
opaque request (sess : @& RawHttpSession) (method : @& String) (path : @& String)
    (hdrNames : @& Array String) (hdrVals : @& Array String)
    (body : @& ByteArray) (timeoutMs : UInt32) : IO ByteArray

@[extern "lean_net_http1_session_close"]
opaque close (sess : @& RawHttpSession) : IO Unit

end RawHttpSession

end NetCore.FFI
