import Lake
open System Lake DSL

private def detectLibFlags : Array String :=
  if System.Platform.isOSX then
    let prefixDir :=
      if System.Platform.target.startsWith "arm64" || System.Platform.target.startsWith "aarch64" then
        "/opt/homebrew/opt"
      else
        "/usr/local/opt"
    #[s!"-L{prefixDir}/libnghttp2/lib",
      s!"-L{prefixDir}/openssl@3/lib",
      "-lnghttp2", "-lssl", "-lcrypto", "-Wl,-dead_strip"]
  else
    -- Link shared libraries by explicit multiarch path on Debian/Ubuntu Linux so Lean's
    -- bundled glibc sysroot (`Scrt1.o`) is never shadowed by host `libc_nonshared.a`.
    if System.Platform.target.startsWith "aarch64" then
      #["/usr/lib/aarch64-linux-gnu/libnghttp2.so",
        "/usr/lib/aarch64-linux-gnu/libssl.so",
        "/usr/lib/aarch64-linux-gnu/libcrypto.so",
        "-Wl,--allow-shlib-undefined"]
    else if System.Platform.target.startsWith "x86_64" then
      #["/usr/lib/x86_64-linux-gnu/libnghttp2.so",
        "/usr/lib/x86_64-linux-gnu/libssl.so",
        "/usr/lib/x86_64-linux-gnu/libcrypto.so",
        "-Wl,--allow-shlib-undefined"]
    else
      #["-lnghttp2", "-lssl", "-lcrypto", "-Wl,--allow-shlib-undefined"]

private def detectIncludeFlags : IO (Array String) := do
  let candidates := #[
    "/opt/homebrew/opt/libnghttp2/include",
    "/opt/homebrew/opt/openssl@3/include",
    "/usr/local/opt/libnghttp2/include",
    "/usr/local/opt/openssl@3/include"
  ]
  let mut out : Array String := #[]
  for dir in candidates do
    if ← System.FilePath.pathExists dir then
      out := out ++ #["-I", dir]
  return out

private def cCompileFlags : Array String :=
  let base := #["-std=gnu11", "-fPIC", "-O2", "-Wall", "-Wextra", "-Werror"]
  if System.Platform.isOSX then base else base ++ #["-pthread", "-U_FORTIFY_SOURCE"]

package «lean-net-core» where
  version := v!"0.1.0"
  description := "Audited, zero-libLean networking stack (HTTP/2 gRPC, HTTP/1.1, TLS 1.3/mTLS, sans-I/O, pooled peers) for Lean 4 daemons"
  homepage := "https://ma2bd.github.io/lean-net-core/"
  keywords := #["networking", "grpc", "http2", "tls", "mtls", "nghttp2", "openssl", "sans-io", "daemon"]
  license := "MIT OR Apache-2.0"
  licenseFiles := #["LICENSE-MIT", "LICENSE-APACHE"]
  readmeFile := "README.md"
  testDriver := "netcore_test"
  leanOptions := #[
    ⟨`weak.warningAsError, true⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`pp.unicode.fun, true⟩
  ]
  moreLinkArgs := detectLibFlags

target net_transport.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "net_transport.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "net_transport.c"
  let incFlags ← detectIncludeFlags
  let weakArgs := #["-I", (← getLeanIncludeDir).toString] ++ incFlags
  buildO oFile srcJob weakArgs cCompileFlags "cc" getLeanTrace

target net_peer.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "net_peer.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "net_peer.c"
  let incFlags ← detectIncludeFlags
  let weakArgs := #["-I", (← getLeanIncludeDir).toString] ++ incFlags
  buildO oFile srcJob weakArgs cCompileFlags "cc" getLeanTrace

target net_client.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "net_client.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "net_client.c"
  let incFlags ← detectIncludeFlags
  let weakArgs := #["-I", (← getLeanIncludeDir).toString] ++ incFlags
  buildO oFile srcJob weakArgs cCompileFlags "cc" getLeanTrace

extern_lib libnetcore_ffi pkg := do
  let trO ← net_transport.o.fetch
  let prO ← net_peer.o.fetch
  let clO ← net_client.o.fetch
  let name := nameToStaticLib "netcore_ffi"
  buildStaticLib (pkg.staticLibDir / name) #[trO, prO, clO]

@[default_target]
lean_lib «NetCore» where
  -- Runtime library root (strictly excludes `NetCore.Spec.*` proof modules and `Lean.*`)
  roots := #[`NetCore]

lean_lib «NetCoreSpec» where
  -- Pure formal specifications & mechanized proofs (zero `@[extern]` / `NetCore.FFI` imports)
  roots := #[`NetCoreSpec]
  globs := #[.one `NetCoreSpec, .submodules `NetCore.Spec]

@[default_target]
lean_exe netcore_test where
  srcDir := "Tests"
  root := `Main
