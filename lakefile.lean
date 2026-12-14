import Lake
open System Lake DSL

private def detectIncludeFlagsIO : IO (Array String) := do
  let mut candidates : Array String := #[]
  if let some dir ← IO.getEnv "NGHTTP2_ROOT_DIR" then
    if !dir.isEmpty then
      candidates := candidates.push s!"{dir}/include"
  if let some dir ← IO.getEnv "OPENSSL_ROOT_DIR" then
    if !dir.isEmpty then
      candidates := candidates.push s!"{dir}/include"
  if System.Platform.isOSX then
    candidates := candidates ++ #[
      "/opt/homebrew/opt/libnghttp2/include",
      "/opt/homebrew/opt/openssl@3/include",
      "/usr/local/opt/libnghttp2/include",
      "/usr/local/opt/openssl@3/include"
    ]
  let mut out : Array String := #[]
  let mut seen : Array String := #[]
  for dir in candidates do
    if !seen.contains dir && (← System.FilePath.pathExists dir) then
      seen := seen.push dir
      out := out ++ #["-I", dir]
  return out

private def detectLibFlagsIO : IO (Array String) := do
  if System.Platform.isOSX then
    let prefixDir :=
      if System.Platform.target.startsWith "arm64" || System.Platform.target.startsWith "aarch64" then
        "/opt/homebrew/opt"
      else
        "/usr/local/opt"
    let ngRoot := match ← IO.getEnv "NGHTTP2_ROOT_DIR" with
      | some d => if d.isEmpty then s!"{prefixDir}/libnghttp2" else d
      | none => s!"{prefixDir}/libnghttp2"
    let sslRoot := match ← IO.getEnv "OPENSSL_ROOT_DIR" with
      | some d => if d.isEmpty then s!"{prefixDir}/openssl@3" else d
      | none => s!"{prefixDir}/openssl@3"
    let ngLib := s!"{ngRoot}/lib"
    let sslLib := s!"{sslRoot}/lib"
    let mut flags : Array String := #[]
    if ← System.FilePath.pathExists ngLib then
      flags := flags ++ #[s!"-L{ngLib}", s!"-Wl,-rpath,{ngLib}"]
    if ← System.FilePath.pathExists sslLib then
      flags := flags ++ #[s!"-L{sslLib}", s!"-Wl,-rpath,{sslLib}"]
    return flags ++ #["-lnghttp2", "-lssl", "-lcrypto", "-Wl,-dead_strip"]
  else
    let mut prefixFlags : Array String := #[]
    if let some d ← IO.getEnv "NGHTTP2_ROOT_DIR" then
      if !d.isEmpty && (← System.FilePath.pathExists s!"{d}/lib") then
        prefixFlags := prefixFlags ++ #[s!"-L{d}/lib", s!"-Wl,-rpath,{d}/lib"]
    if let some d ← IO.getEnv "OPENSSL_ROOT_DIR" then
      if !d.isEmpty && (← System.FilePath.pathExists s!"{d}/lib") then
        prefixFlags := prefixFlags ++ #[s!"-L{d}/lib", s!"-Wl,-rpath,{d}/lib"]
    if !prefixFlags.isEmpty then
      return prefixFlags ++ #["-lnghttp2", "-lssl", "-lcrypto", "-Wl,--allow-shlib-undefined"]
    -- Link shared libraries by explicit multiarch path on Debian/Ubuntu Linux when present
    -- so Lean's bundled glibc sysroot (`Scrt1.o`) is never shadowed by host `libc_nonshared.a`.
    -- Fall back to `-lnghttp2 -lssl -lcrypto` on non-Debian distros (Fedora/Arch/NixOS/Alpine).
    let multiarchDir? : Option String :=
      if System.Platform.target.startsWith "aarch64" then some "/usr/lib/aarch64-linux-gnu"
      else if System.Platform.target.startsWith "x86_64" then some "/usr/lib/x86_64-linux-gnu"
      else none
    if let some dir := multiarchDir? then
      let ng := s!"{dir}/libnghttp2.so"
      let ssl := s!"{dir}/libssl.so"
      let crypto := s!"{dir}/libcrypto.so"
      if (← System.FilePath.pathExists ng) &&
         (← System.FilePath.pathExists ssl) &&
         (← System.FilePath.pathExists crypto) then
        return #[ng, ssl, crypto, "-Wl,--allow-shlib-undefined"]
    return #["-lnghttp2", "-lssl", "-lcrypto", "-Wl,--allow-shlib-undefined"]

private def detectLibFlags : Array String :=
  run_io detectLibFlagsIO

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
  let incFlags ← detectIncludeFlagsIO
  let weakArgs := #["-I", (← getLeanIncludeDir).toString] ++ incFlags
  buildO oFile srcJob weakArgs cCompileFlags "cc" getLeanTrace

target net_peer.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "net_peer.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "net_peer.c"
  let incFlags ← detectIncludeFlagsIO
  let weakArgs := #["-I", (← getLeanIncludeDir).toString] ++ incFlags
  buildO oFile srcJob weakArgs cCompileFlags "cc" getLeanTrace

target net_client.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "net_client.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "net_client.c"
  let incFlags ← detectIncludeFlagsIO
  let weakArgs := #["-I", (← getLeanIncludeDir).toString] ++ incFlags
  buildO oFile srcJob weakArgs cCompileFlags "cc" getLeanTrace

-- Test-only C helpers (SIGTERM trigger, fd/eventfd poll, TLS close_notify & raw HTTP/2 test probes).
-- Linked ONLY into `netcore_test` — NEVER included in `libnetcore_ffi` or production TCB.
target test_helpers.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "test_helpers.o"
  let srcJob ← inputTextFile <| pkg.dir / "Tests" / "test_helpers.c"
  let incFlags ← detectIncludeFlagsIO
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
  moreLinkObjs := #[test_helpers.o]
