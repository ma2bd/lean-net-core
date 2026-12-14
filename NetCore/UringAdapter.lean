import NetCore.SansIoServer

/-!
# Zero-Dependency `lean-io-uring` `SansIoTransport` Adapter (`NetCore/UringAdapter.lean`)

Provides a clean bridge from `NetCore.SansIoServer` to `Uring.Daemon.LinuxReactor.SansIoTransport`
(from `lean-io-uring` commit `cfa9a8f`+) WITHOUT forcing consumers that do not use Linux
`io_uring` to fetch or link `lean-io-uring`.

In a consumer that imports `Uring.Daemon.LinuxReactor`, wiring `SansIoServer` into
`Uring.Daemon.LinuxReactor.openStrict` is a single line:
```lean
let srv ← NetCore.SansIoServer.start tls
let transport := NetCore.UringAdapter.toSansIoTransport Uring.Daemon.LinuxReactor.SansIoTransport.mk srv
```
-/

namespace NetCore.UringAdapter

open NetCore

/-- Structural mirror of `Uring.Daemon.LinuxReactor.SansIoTransport`. -/
structure SansIoTransportHooks where
  /-- Register a newly accepted client fd; returns an opaque connection ID. -/
  onConnOpen      : Int32 → IO UInt64
  /-- Feed raw wire bytes received from the socket (empty `ByteArray` signals EOF / close). -/
  onConnFeed      : UInt64 → ByteArray → IO Unit
  /-- Drain up to `maxBytes` of outbound wire bytes ready to `IORING_OP_SEND`. -/
  takeConnOut     : UInt64 → UInt32 → IO ByteArray
  /-- Return `true` once the protocol layer has finished flushing and wants the fd closed. -/
  connShouldClose : UInt64 → IO Bool
  /-- Notify the protocol layer that the connection is being torn down. -/
  onConnClose     : UInt64 → IO Unit
  /-- Pop the next decoded application event code (`0` = none, non-zero otherwise). -/
  popEvent        : IO UInt8
  /-- Cleanup hook invoked when the external reactor closes. -/
  stop            : IO Unit

/-- Convert a `SansIoServer` into `SansIoTransportHooks`. -/
def toHooks (srv : SansIoServer) : SansIoTransportHooks where
  onConnOpen      := fun fd => srv.connOpen fd
  onConnFeed      := fun cid data => srv.connFeed cid data
  takeConnOut     := fun cid maxBytes => srv.connTakeOut cid maxBytes
  connShouldClose := fun cid => srv.connShouldClose cid
  onConnClose     := fun cid => srv.connClose cid
  popEvent        := srv.popEventCode
  stop            := srv.stop

/-- Constructor-polymorphic adapter that directly constructs `Uring.Daemon.LinuxReactor.SansIoTransport`
(or any record with the exact same 7 callback fields) without introducing a Lake dependency on
`io-uring`:
```lean
NetCore.UringAdapter.toSansIoTransport Uring.Daemon.LinuxReactor.SansIoTransport.mk srv
``` -/
@[inline] def toSansIoTransport {T : Type}
    (mk : (Int32 → IO UInt64) →
          (UInt64 → ByteArray → IO Unit) →
          (UInt64 → UInt32 → IO ByteArray) →
          (UInt64 → IO Bool) →
          (UInt64 → IO Unit) →
          IO UInt8 →
          IO Unit → T)
    (srv : SansIoServer) : T :=
  mk
    (fun fd => srv.connOpen fd)
    (fun cid data => srv.connFeed cid data)
    (fun cid maxBytes => srv.connTakeOut cid maxBytes)
    (fun cid => srv.connShouldClose cid)
    (fun cid => srv.connClose cid)
    srv.popEventCode
    srv.stop

end NetCore.UringAdapter
