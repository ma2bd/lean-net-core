# `lean-net-core` (`NetCore`)

An audited, zero-`libLean` networking library in Lean 4 for distributed protocols and high-performance daemons: HTTP/2 gRPC, HTTP/1.1 keep-alive, OpenSSL 3 TLS 1.3 / mTLS, a sans-I/O reactor seam, non-blocking pooled peer links, and formally verified stream framing.

## Architecture & Layer Discipline

| Layer | Modules | Description |
|---|---|---|
| **Pure Wire & Protocol (Layer 2)** | `NetCore.Wire`, `NetCore.Grpc` | Zero `IO`, zero `@[extern]`, zero `partial`. gRPC 5-byte framing, canonical status codes (`0..16`), generic/peer/versioned binary framing (`splitFrames` / `encodeFrame` with bounded `maxFrameBytes`), HTTP/1.1 response formatting, endpoint URL parsing, constant-time token equality. |
| **Formal Proofs (Proof-Only)** | `NetCoreSpec` (`NetCore/Spec/*.lean`) | Never imported by runtime `NetCore`. Zero `sorry`, zero Mathlib, strictly `{propext, Classical.choice, Quot.sound}`. Formalizes round-trips, multi-frame round-trips, arbitrary TCP chunk-split equivalence (down to 1-byte segmentation), and bounds/compression/version enforcement. |
| **Audited C FFI (Layer 4)** | `NetCore.FFI`, `c/net_transport.c`, `c/net_peer.c`, `c/net_client.c` | Lean `External` handles with explicit closed guards and GC finalizers (double-close safe, zero UAF), `-std=gnu11 -Wall -Wextra -Werror`, `SIGPIPE` ignored + `MSG_NOSIGNAL`/`SO_NOSIGPIPE`, strict frame/header/connection/buffer bounds. |
| **Server & Reactor** | `NetCore.SansIoServer`, `NetCore.UringAdapter`, `NetCore.PortableServer`, `NetCore.Server` | Single-port HTTP/2 gRPC (`nghttp2`, unary + server-streaming + bidi-streaming) + HTTP/1.1 fallback + OpenSSL 3 memory-BIO TLS 1.3 / mTLS (`ALPN h2`/`http/1.1`, peer X.509 CN & Bearer/Authorization token extraction) + `unix://`. Runs either on the portable `kqueue`/`epoll` reactor (with `watchFd` and async-signal-safe self-pipe `SIGINT`/`SIGTERM`) or sans-I/O (`external_io = 1`) plugged into `Uring.Daemon.LinuxReactor.SansIoTransport`. |
| **Pooled Peer Transport** | `NetCore.PeerTransport` | Non-blocking persistent outbound TCP + OpenSSL 3 TLS 1.3 / mTLS connection pool (`TCP_NODELAY`, zero-copy coalesced `sendmsg`, bounded queues & frame sizes, automatic reconnect). Exposes `pollFd` (`kqueue`/`epoll` for `PortableServer.watchFd`) and optional Linux `wakeFd?` (`eventfd(2)` for `io_uring` `IORING_OP_READ` wakeups). |
| **Native Client** | `NetCore.Client` | Reusable `nghttp2` + OpenSSL 3 TLS 1.3 / mTLS client (`GrpcClient` unary & server/bidi streaming, one-shot `HttpClient`, and persistent keep-alive `HttpSession` over TCP, TLS/mTLS, and `unix://`). |

## Plugging into `lean-io-uring`

`NetCore.UringAdapter` bridges `SansIoServer` directly into `Uring.Daemon.LinuxReactor.SansIoTransport` without forcing consumers that do not use Linux `io_uring` to link `lean-io-uring`:

```lean
let sansIo ← NetCore.SansIoServer.start tlsCfg
let transport := NetCore.UringAdapter.toSansIoTransport
  Uring.Daemon.LinuxReactor.SansIoTransport.mk sansIo
```

For peer wakeup on Linux `io_uring`, start `PeerTransport` with `useEventFdWakeup := true` and pass `← peer.wakeFd?` to `Uring.Daemon.LinuxReactor.openStrict (wakeFd? := ...)`. On portable `kqueue`/`epoll`, pass `← peer.pollFd` to `PortableServer.watchFd`.

## Build, Test & Audit

Requires Lean `v4.36.0` (`lean-toolchain`), `libnghttp2`, and `openssl@3` (`libssl`, `libcrypto`).

```bash
# Build runtime library, proof library, and test binary
lake build NetCore NetCoreSpec netcore_test

# Run all 3 audit gates (proof axioms, exact TCB.allowlist, spec/runtime & zero-libLean purity)
lake env lean Audit.lean

# Run full integration test suite (h2c, HTTP/1.1, TLS 1.3/mTLS, unix://, sans-I/O, peers, SIGTERM)
lake exe netcore_test

# Build doc-gen4 API documentation locally
(cd docbuild && lake update lean-net-core && lake build NetCore:docs NetCoreSpec:docs)
```

## API Documentation

API documentation for both `NetCore` and `NetCoreSpec` is automatically built with `doc-gen4` and deployed to GitHub Pages on pushes to `main` via [.github/workflows/docs.yml](.github/workflows/docs.yml):

- https://ma2bd.github.io/lean-net-core/

## License

Dual-licensed under [MIT](LICENSE-MIT) OR [Apache-2.0](LICENSE-APACHE).
