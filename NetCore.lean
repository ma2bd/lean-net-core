import NetCore.Wire
import NetCore.Grpc
import NetCore.FFI
import NetCore.SansIoServer
import NetCore.UringAdapter
import NetCore.PortableServer
import NetCore.Server
import NetCore.PeerTransport
import NetCore.Client

/-!
# `NetCore` — Audited, Zero-`libLean` Networking Stack for Lean 4 Daemons

Runtime library root re-exporting all runtime modules:
- `NetCore.Wire`: Pure Layer 2 binary framing, HTTP/1.1 response formatting, endpoint parsing.
- `NetCore.Grpc`: Pure Layer 2 gRPC 5-byte framing, canonical status codes (`0..16`), event model.
- `NetCore.FFI`: Audited `@[extern "lean_net_*"]` C FFI bindings and External handle types.
- `NetCore.SansIoServer`: Sans-I/O (`external_io = 1`) `nghttp2` + HTTP/1.1 + OpenSSL 3 memory-BIO engine.
- `NetCore.UringAdapter`: Zero-dependency bridge into `Uring.Daemon.LinuxReactor.SansIoTransport`.
- `NetCore.PortableServer`: Cross-platform `kqueue`/`epoll` reactor with `watchFd` and self-pipe `SIGINT`/`SIGTERM`.
- `NetCore.Server`: Unified server facade switching seamlessly between portable and `io_uring` drivers.
- `NetCore.PeerTransport`: Persistent pooled TCP + OpenSSL 3 TLS 1.3 / mTLS peer transport (`pollFd` + Linux `wakeFd?`).
- `NetCore.Client`: Native HTTP/2 gRPC (unary, server-stream, bidi-stream) + HTTP/1.1 + TLS 1.3 / mTLS client.

Strictly excludes `NetCore.Spec.*` and `Lean.*` (verified by Gate 3 of `Audit.lean`).
-/
