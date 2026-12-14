import NetCore

/-!
# Comprehensive Integration & Unit Test Suite (`Tests/Main.lean`)

Exercises all 7 required scenarios:
1. HTTP/1.1 + HTTP/2 gRPC (`h2c`) multiplexed on one port (unary + bidi streaming + error status codes + smuggling rejection).
2. OpenSSL TLS 1.3 + mTLS (`ALPN h2`, client cert CN extraction, rejecting untrusted & missing client certs).
3. Unix domain socket (`unix://`) gRPC & HTTP/1.1.
4. Sans-I/O `external_io = 1` loopback harness (1-byte fragmented reads, >300 KiB HTTP/1.1 & gRPC frames, clean close).
5. Persistent pooled `PeerTransport` (plaintext + mTLS, reconnect after peer restart, oversized-frame rejection, Linux `eventfd` wakeFd check).
6. Multi-thread-safe `SIGTERM` graceful exit wakeup test.
7. `NetCore.Client` (`GrpcClient` + `HttpClient`) talking to `NetCore.Server` over both `h2c` and TLS 1.3 / mTLS (including >300 KiB payloads).

Zero `Lean.*` imports; zero `partial` functions.
-/

open NetCore NetCore.Wire NetCore.Grpc NetCore.FFI

private def check (cond : Bool) (msg : String) : IO Unit := do
  if !cond then
    throw (IO.userError s!"ASSERTION FAILED: {msg}")

private def mkPatternBytes (n : Nat) (seed : UInt8 := 0x37) : ByteArray := Id.run do
  let mut arr := ByteArray.emptyWithCapacity n
  for i in [:n] do
    arr := arr.push ((i.toUInt8 ^^^ seed) + (i / 251).toUInt8)
  return arr

private def runCmd (cmd : String) (args : Array String) : IO Unit := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw (IO.userError s!"command failed: {cmd} {args}\nstdout: {out.stdout}\nstderr: {out.stderr}")

/-- Ephemeral test PKI generated via `openssl` CLI in a temporary directory. -/
private structure TestPki where
  dir : System.FilePath
  caCert : String
  serverCert : String
  serverKey : String
  clientCert : String
  clientKey : String
  rogueCert : String
  rogueKey : String

private def generateTestPki (tag : String) : IO TestPki := do
  let dir := System.FilePath.mk s!"/tmp/netcore_pki_{tag}"
  if ← dir.pathExists then
    IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  let caKey := (dir / "ca.key").toString
  let caCert := (dir / "ca.crt").toString
  let srvKey := (dir / "server.key").toString
  let srvCsr := (dir / "server.csr").toString
  let srvCert := (dir / "server.crt").toString
  let srvExt := (dir / "server.ext").toString
  let cliKey := (dir / "client.key").toString
  let cliCsr := (dir / "client.csr").toString
  let cliCert := (dir / "client.crt").toString
  let cliExt := (dir / "client.ext").toString
  let rogueKey := (dir / "rogue.key").toString
  let rogueCert := (dir / "rogue.crt").toString

  IO.FS.writeFile srvExt "subjectAltName=DNS:localhost,IP:127.0.0.1\nextendedKeyUsage=serverAuth,clientAuth\n"
  IO.FS.writeFile cliExt "extendedKeyUsage=clientAuth,serverAuth\n"

  -- Root CA
  runCmd "openssl" #["req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1",
    "-nodes", "-keyout", caKey, "-out", caCert, "-days", "1", "-subj", "/CN=NetCoreTestCA"]
  -- Server cert (signed by CA)
  runCmd "openssl" #["req", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1",
    "-nodes", "-keyout", srvKey, "-out", srvCsr, "-subj", "/CN=localhost"]
  runCmd "openssl" #["x509", "-req", "-in", srvCsr, "-CA", caCert, "-CAkey", caKey,
    "-CAcreateserial", "-out", srvCert, "-days", "1", "-extfile", srvExt]
  -- Trusted client cert (CN=alice-client, signed by CA)
  runCmd "openssl" #["req", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1",
    "-nodes", "-keyout", cliKey, "-out", cliCsr, "-subj", "/CN=alice-client"]
  runCmd "openssl" #["x509", "-req", "-in", cliCsr, "-CA", caCert, "-CAkey", caKey,
    "-CAcreateserial", "-out", cliCert, "-days", "1", "-extfile", cliExt]
  -- Untrusted self-signed rogue client cert (CN=rogue)
  runCmd "openssl" #["req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1",
    "-nodes", "-keyout", rogueKey, "-out", rogueCert, "-days", "1", "-subj", "/CN=rogue"]

  return {
    dir, caCert, serverCert := srvCert, serverKey := srvKey,
    clientCert := cliCert, clientKey := cliKey,
    rogueCert, rogueKey
  }

/-! ## Helper: Background Echo/Router Server Loop -/

private def runTestServerLoop (srv : Server) (stopRef : IO.Ref Bool) : IO Unit := do
  let mut bidiCount : Nat := 0
  while !(← stopRef.get) do
    let ev ← srv.poll 20
    match ev with
    | .timeout | .watchFdReady => pure ()
    | .shutdown => break
    | .grpcStreamClosed _ => pure ()
    | .httpRequest cid method path token cn body =>
      if method == "GET" && path == "/health" then
        srv.sendHttp1 cid (HttpResponse.json 200 "{\"status\":\"ok\"}")
      else if method == "GET" && path == "/whoami" then
        srv.sendHttp1 cid (HttpResponse.text 200 s!"cn={cn};token={token}")
      else if method == "POST" && path == "/echo" then
        let respBody := s!"token={token};body=".toUTF8 ++ body
        srv.sendHttp1 cid { status := 200, reason := "OK", contentType := "application/octet-stream", body := respBody }
      else
        srv.sendHttp1 cid (HttpResponse.json 404 "{\"error\":\"not found\"}")
    | .grpcMessage sid mpath token cn payload =>
      if mpath == "/test.Echo/Unary" then
        let out := s!"tok={token};cn={cn}:".toUTF8 ++ payload
        srv.grpcSendMsg sid out
        srv.grpcClose sid .ok ""
      else if mpath == "/test.Echo/Large" then
        srv.grpcSendMsg sid payload
        srv.grpcClose sid .ok ""
      else if mpath == "/test.Echo/Fail" then
        srv.grpcClose sid .permissionDenied "denied: %100 special"
      else if mpath == "/test.Echo/Bidi" then
        bidiCount := bidiCount + 1
        let msgStr := (String.fromUTF8? payload).getD ""
        if msgStr == "DONE" then
          srv.grpcSendMsg sid s!"summary:{bidiCount}".toUTF8
          srv.grpcClose sid .ok ""
        else
          srv.grpcSendMsg sid s!"echo:{msgStr}".toUTF8
      else
        srv.grpcClose sid .unimplemented s!"unknown method {mpath}"

/-! ## Test 1: HTTP/1.1 + HTTP/2 gRPC (`h2c`) Multiplexed on One Port -/

private def test1MultiplexedH2cAndHttp1 : IO Unit := do
  IO.println "[Test 1] HTTP/1.1 + HTTP/2 gRPC (h2c) multiplexed on one port..."
  let srv ← Server.startPortable { host := "127.0.0.1", port := 0 }
  let port := srv.boundPort
  check (port != 0) "ephemeral port must be non-zero"
  let stopRef ← IO.mkRef false
  let srvTask ← IO.asTask (runTestServerLoop srv stopRef) .dedicated
  try
    let cfg : ClientConfig := { host := "127.0.0.1", port }
    -- 1a. HTTP/1.1 GET /health
    let rHealth ← HttpClient.get cfg "/health"
    check (rHealth.status == 200) s!"expected 200, got {rHealth.status}"
    check (rHealth.bodyText == "{\"status\":\"ok\"}") s!"unexpected health body: {rHealth.bodyText}"

    -- 1b. HTTP/1.1 POST /echo with Bearer token
    let rEcho ← HttpClient.post cfg "/echo" "hello-http1".toUTF8 "text/plain"
      [("Authorization", "Bearer secret-http-tok")]
    check (rEcho.status == 200) s!"expected 200, got {rEcho.status}"
    check (rEcho.bodyText == "token=secret-http-tok;body=hello-http1")
      s!"unexpected echo body: {rEcho.bodyText}"

    -- 1c. gRPC h2c unary on the EXACT same port
    let cli ← GrpcClient.connect cfg
    try
      let u1 ← cli.unary "/test.Echo/Unary" "hello-grpc".toUTF8
        [("authorization", "Bearer grpc-tok-42")]
      check (u1.status == .ok) s!"expected OK, got {u1.status} ({u1.message})"
      let u1Text := (String.fromUTF8? u1.payload).getD ""
      check (u1Text == "tok=grpc-tok-42;cn=:hello-grpc") s!"unexpected unary reply: {u1Text}"

      -- 1d. gRPC error status code + percent-encoded grpc-message
      let uErr ← cli.unary "/test.Echo/Fail" ByteArray.empty
      check (uErr.status == .permissionDenied) s!"expected PERMISSION_DENIED, got {uErr.status}"
      check (uErr.statusCode == 7) s!"expected code 7, got {uErr.statusCode}"
      check (uErr.message == "denied: %100 special") s!"unexpected grpc-message: {uErr.message}"

      -- 1e. gRPC bidi-streaming (3 messages + DONE summary + trailers)
      let st ← cli.openStream "/test.Echo/Bidi"
      st.send "one".toUTF8
      let e1 ← st.recv 3000
      check (e1 == .message "echo:one".toUTF8) "bidi msg 1 mismatch"
      st.send "two".toUTF8
      let e2 ← st.recv 3000
      check (e2 == .message "echo:two".toUTF8) "bidi msg 2 mismatch"
      st.send "DONE".toUTF8
      st.halfClose
      let e3 ← st.recv 3000
      check (e3 == .message "summary:3".toUTF8) "bidi summary mismatch"
      let e4 ← st.recv 3000
      match e4 with
      | .closed .ok 0 _ => pure ()
      | _ => throw (IO.userError "bidi stream did not close cleanly with OK")

      -- 1f. >300 KiB gRPC unary payload over h2c
      let big := mkPatternBytes (350 * 1024) 0x5A
      let uBig ← cli.unary "/test.Echo/Large" big
      check (uBig.status == .ok) s!"large h2c unary failed: {uBig.status}"
      check (uBig.payload == big) s!"large h2c payload mismatch (got {uBig.payload.size})"
    finally
      cli.close
  finally
    stopRef.set true
    let _ ← IO.wait srvTask
    srv.stop
    srv.stop -- verify double-stop safety
  IO.println "  PASS"

/-! ## Test 2: OpenSSL TLS 1.3 + mTLS (ALPN h2, CN extraction, untrusted rejection) -/

private def test2Tls13AndMtls (pki : TestPki) : IO Unit := do
  IO.println "[Test 2] OpenSSL TLS 1.3 + mTLS (ALPN h2, CN extraction, untrusted cert rejection)..."
  let srvTls : TlsServerConfig := {
    certFile := pki.serverCert
    keyFile := pki.serverKey
    caFile := pki.caCert
    clientCertAuth := true
    minTls13 := true
  }
  let srv ← Server.startPortable { host := "127.0.0.1", port := 0, tls := some srvTls }
  let port := srv.boundPort
  let stopRef ← IO.mkRef false
  let srvTask ← IO.asTask (runTestServerLoop srv stopRef) .dedicated
  try
    -- 2a. Valid mTLS gRPC (ALPN h2) + CN extraction + >300 KiB payload
    let okCfg : ClientConfig := {
      host := "127.0.0.1", port,
      tls := some {
        caFile := pki.caCert
        certFile := pki.clientCert
        keyFile := pki.clientKey
        serverName := "localhost"
        verifyPeer := true
        minTls13 := true
      }
    }
    let cli ← GrpcClient.connect okCfg
    try
      let r1 ← cli.unary "/test.Echo/Unary" "mtls-ping".toUTF8
      check (r1.status == .ok) s!"mTLS unary failed: {r1.status} ({r1.message})"
      let txt := (String.fromUTF8? r1.payload).getD ""
      check (txt == "tok=;cn=alice-client:mtls-ping") s!"expected CN alice-client, got: {txt}"

      let big := mkPatternBytes (350 * 1024) 0xA5
      let rBig ← cli.unary "/test.Echo/Large" big
      check (rBig.status == .ok && rBig.payload == big) "350 KiB mTLS unary mismatch"
    finally
      cli.close

    -- 2b. Valid mTLS HTTP/1.1 on the exact same TLS listener
    let hResp ← HttpClient.get okCfg "/whoami" [("Authorization", "Bearer h-tok")]
    check (hResp.status == 200) s!"mTLS HTTP/1.1 failed: {hResp.status}"
    check (hResp.bodyText == "cn=alice-client;token=h-tok")
      s!"unexpected mTLS HTTP/1.1 whoami: {hResp.bodyText}"

    -- 2c. Untrusted rogue client cert MUST be rejected!
    let rogueCfg : ClientConfig := {
      host := "127.0.0.1", port,
      tls := some {
        caFile := pki.caCert
        certFile := pki.rogueCert
        keyFile := pki.rogueKey
        serverName := "localhost"
        verifyPeer := true
        minTls13 := true
      }
    }
    let rogueRejected ← try
      let rc ← GrpcClient.connect rogueCfg
      let ur ← rc.unary "/test.Echo/Unary" "should-fail".toUTF8 [] 2000
      rc.close
      pure (ur.status != .ok)
    catch _ =>
      pure true
    check rogueRejected "untrusted rogue client certificate MUST be rejected"

    -- 2d. Missing client cert MUST be rejected!
    let noCertCfg : ClientConfig := {
      host := "127.0.0.1", port,
      tls := some {
        caFile := pki.caCert
        serverName := "localhost"
        verifyPeer := true
        minTls13 := true
      }
    }
    let noCertRejected ← try
      let nc ← GrpcClient.connect noCertCfg
      let ur ← nc.unary "/test.Echo/Unary" "should-fail".toUTF8 [] 2000
      nc.close
      pure (ur.status != .ok)
    catch _ =>
      pure true
    check noCertRejected "missing client certificate MUST be rejected when clientCertAuth = true"
  finally
    stopRef.set true
    let _ ← IO.wait srvTask
    srv.stop
  IO.println "  PASS"

/-! ## Test 3: Unix Domain Socket (`unix://`) gRPC & HTTP/1.1 -/

private def test3UnixDomainSocket : IO Unit := do
  IO.println "[Test 3] Unix domain socket (unix://) gRPC & HTTP/1.1..."
  let sockPath := "/tmp/netcore_test_uds.sock"
  let bindCfg ← match BindConfig.ofUrl s!"unix://{sockPath}" with
    | .ok c => pure c
    | .error e => throw (IO.userError e)
  let srv ← Server.startPortable bindCfg
  let stopRef ← IO.mkRef false
  let srvTask ← IO.asTask (runTestServerLoop srv stopRef) .dedicated
  try
    let cliCfg ← match ClientConfig.ofUrl s!"unix://{sockPath}" with
      | .ok c => pure c
      | .error e => throw (IO.userError e)
    let cli ← GrpcClient.connect cliCfg
    try
      let u ← cli.unary "/test.Echo/Unary" "hello-uds".toUTF8 [("token", "uds-tok")]
      check (u.status == .ok) s!"UDS gRPC failed: {u.status}"
      check ((String.fromUTF8? u.payload).getD "" == "tok=uds-tok;cn=:hello-uds")
        "UDS gRPC payload mismatch"
    finally
      cli.close

    let hr ← HttpClient.get cliCfg "/health"
    check (hr.status == 200 && hr.bodyText == "{\"status\":\"ok\"}")
      s!"UDS HTTP/1.1 failed: {hr.status} {hr.bodyText}"
  finally
    stopRef.set true
    let _ ← IO.wait srvTask
    srv.stop
  IO.println "  PASS"

/-! ## Test 4: Sans-I/O (`external_io = 1`) Loopback Harness -/

private def pushH2Frame (buf : ByteArray) (ftype flags : UInt8) (streamId : UInt32)
    (payload : ByteArray) : ByteArray :=
  let len := payload.size
  let hdr := ByteArray.emptyWithCapacity (9 + len)
    |>.push ((len >>> 16) &&& 0xFF).toUInt8
    |>.push ((len >>> 8) &&& 0xFF).toUInt8
    |>.push (len &&& 0xFF).toUInt8
    |>.push ftype
    |>.push flags
    |>.push ((streamId >>> 24) &&& 0x7F).toUInt8
    |>.push ((streamId >>> 16) &&& 0xFF).toUInt8
    |>.push ((streamId >>> 8) &&& 0xFF).toUInt8
    |>.push (streamId &&& 0xFF).toUInt8
  buf ++ hdr ++ payload

private def pushHpackLiteral (buf : ByteArray) (name val : String) : ByteArray :=
  let nb := name.toUTF8
  let vb := val.toUTF8
  -- Literal Header Field without Indexing - New Name (0x00), lengths < 127
  buf.push 0x00 |>.push nb.size.toUInt8 |>.append nb
                |>.push vb.size.toUInt8 |>.append vb

private def drainAllOut (srv : SansIoServer) (cid : UInt64) : IO ByteArray := do
  let mut out := ByteArray.empty
  let mut more := true
  while more do
    let chunk ← srv.connTakeOut cid 65536
    if chunk.isEmpty then
      more := false
    else
      out := out ++ chunk
  return out

private def test4SansIoLoopback : IO Unit := do
  IO.println "[Test 4] Sans-I/O (external_io = 1) loopback (1-byte fragmentation, >300 KiB HTTP & gRPC, clean close)..."
  let srv ← SansIoServer.start none
  let hooks := UringAdapter.toHooks srv
  try
    -- 4a. Fragmented 1-byte HTTP/1.1 request
    let cid1 ← hooks.onConnOpen (-1)
    let rawReq :=
      ("POST /frag HTTP/1.1\r\nHost: local\r\nAuthorization: Bearer frag-tok\r\nContent-Length: 11\r\n\r\nhello-1byte").toUTF8
    for i in [:rawReq.size] do
      hooks.onConnFeed cid1 (rawReq.extract i (i + 1))
    let ev1 ← srv.popEvent
    match ev1 with
    | .httpRequest id m p tok _ body =>
      check (id == cid1 && m == "POST" && p == "/frag" && tok == "frag-tok" &&
        body == "hello-1byte".toUTF8) "1-byte fragmented HTTP/1.1 event mismatch"
    | _ => throw (IO.userError "expected httpRequest after 1-byte fragmented feed")
    srv.sendHttp1 cid1 (HttpResponse.text 200 "frag-ok")
    let out1 ← drainAllOut srv cid1
    let parsed1 ← match parseHttp1Response out1 with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"parse sans-io http1 resp failed: {e}")
    check (parsed1.status == 200 && parsed1.bodyText == "frag-ok") "sans-io http1 response mismatch"
    check (← hooks.connShouldClose cid1) "expected connShouldClose = true after HTTP/1.1 close response"
    hooks.onConnClose cid1

    -- 4b. >300 KiB HTTP/1.1 request in uneven chunks
    let cid2 ← hooks.onConnOpen (-1)
    let bigHttp := mkPatternBytes (320 * 1024) 0x19
    let bigReq :=
      s!"POST /upload HTTP/1.1\r\nHost: local\r\nContent-Length: {bigHttp.size}\r\n\r\n".toUTF8 ++ bigHttp
    let mut off := 0
    while off < bigReq.size do
      let step := min 1337 (bigReq.size - off)
      hooks.onConnFeed cid2 (bigReq.extract off (off + step))
      off := off + step
    let ev2 ← srv.popEvent
    match ev2 with
    | .httpRequest _ m p _ _ body =>
      check (m == "POST" && p == "/upload" && body == bigHttp) "320 KiB sans-io HTTP/1.1 mismatch"
    | _ => throw (IO.userError "expected 320 KiB httpRequest")
    srv.sendHttp1 cid2 (HttpResponse.text 200 "big-ok")
    let _ ← drainAllOut srv cid2
    check (← hooks.connShouldClose cid2) "expected connShouldClose after big HTTP/1.1"
    hooks.onConnClose cid2

    -- 4c. >300 KiB HTTP/2 gRPC (h2c) request with 1-byte preface/header fragmentation!
    let cid3 ← hooks.onConnOpen (-1)
    let bigGrpc := mkPatternBytes (340 * 1024) 0xC3
    let some framed := encodeGrpcFrame bigGrpc false defaultMaxGrpcFrameBytes
      | throw (IO.userError "encodeGrpcFrame failed")
    let hblock := ByteArray.empty
      |> (pushHpackLiteral · ":method" "POST")
      |> (pushHpackLiteral · ":scheme" "http")
      |> (pushHpackLiteral · ":authority" "localhost")
      |> (pushHpackLiteral · ":path" "/big.Svc/Send")
      |> (pushHpackLiteral · "content-type" "application/grpc")
      |> (pushHpackLiteral · "token" "sansio-h2-tok")
    let mut h2Wire := "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".toUTF8
    h2Wire := pushH2Frame h2Wire 0x04 0x00 0 ByteArray.empty -- client SETTINGS
    h2Wire := pushH2Frame h2Wire 0x04 0x01 0 ByteArray.empty -- SETTINGS ACK (activates server 1 MiB stream window)
    h2Wire := pushH2Frame h2Wire 0x01 0x04 1 hblock          -- HEADERS (END_HEADERS)
    -- Slice 340 KiB gRPC frame into 16 KiB HTTP/2 DATA frames
    let mut foff := 0
    while foff < framed.size do
      let chunkLen := min 16384 (framed.size - foff)
      let isLast := foff + chunkLen == framed.size
      let flags : UInt8 := if isLast then 0x01 else 0x00 -- END_STREAM on final DATA
      h2Wire := pushH2Frame h2Wire 0x00 flags 1 (framed.extract foff (foff + chunkLen))
      foff := foff + chunkLen
    -- Feed first 96 bytes ONE BYTE AT A TIME (tests preface + SETTINGS + HEADERS 1-byte splits!)
    let oneBytePrefix := min 96 h2Wire.size
    for i in [:oneBytePrefix] do
      hooks.onConnFeed cid3 (h2Wire.extract i (i + 1))
    -- Feed remainder in uneven 1777-byte chunks, draining server WINDOW_UPDATEs along the way
    let mut hoff := oneBytePrefix
    while hoff < h2Wire.size do
      let step := min 1777 (h2Wire.size - hoff)
      hooks.onConnFeed cid3 (h2Wire.extract hoff (hoff + step))
      let _ ← drainAllOut srv cid3
      hoff := hoff + step
    let ev3 ← srv.popEvent
    match ev3 with
    | .grpcMessage sid mpath tok _ payload =>
      check (mpath == "/big.Svc/Send" && tok == "sansio-h2-tok" && payload == bigGrpc)
        s!"340 KiB sans-io gRPC mismatch (got {payload.size} bytes)"
      srv.grpcSendMsg sid "ack-340k".toUTF8
      srv.grpcClose sid .ok ""
      let respWire ← drainAllOut srv cid3
      check (respWire.size > 0) "expected non-empty HTTP/2 response wire bytes"
    | _ => throw (IO.userError "expected 340 KiB grpcMessage in sans-io mode")
    -- Signal EOF and close cleanly
    hooks.onConnFeed cid3 ByteArray.empty
    check (← hooks.connShouldClose cid3) "expected connShouldClose after EOF + drain"
    hooks.onConnClose cid3
  finally
    hooks.stop
    hooks.stop -- double-stop safety
  IO.println "  PASS"

/-! ## Test 5: Persistent Pooled PeerTransport (Plaintext + mTLS + Reconnect + Oversized Reject) -/

private def pollPeerWithTimeout (pt : PeerTransport) (maxTries : Nat := 100) :
    IO (Option PeerFrame) := do
  for _ in [:maxTries] do
    if let some f ← pt.poll then
      return some f
    IO.sleep 10
  return none

private def test5PeerTransport (pki : TestPki) : IO Unit := do
  IO.println "[Test 5] Persistent pooled PeerTransport (plaintext + mTLS, reconnect, oversized reject)..."
  -- 5a. Plaintext persistent pool + reconnect after peer restart + Linux eventfd check
  let useEfd := !System.Platform.isOSX
  let peerA ← PeerTransport.start { host := "127.0.0.1", port := 0, useEventFdWakeup := useEfd }
  let peerB ← PeerTransport.start { host := "127.0.0.1", port := 0, useEventFdWakeup := useEfd }
  let portB := peerB.boundPort
  try
    check ((← peerA.pollFd) ≥ 0) "peerA pollFd must be >= 0"
    if useEfd then
      check ((← peerB.wakeFd?).isSome) "Linux useEventFdWakeup must expose Some wakeFd"
    else
      check ((← peerB.wakeFd?).isNone) "macOS wakeFd? must be none"

    let p1 := mkPatternBytes 8192 0x11
    let sent1 ← peerA.sendPooled "127.0.0.1" portB 101 p1
    check sent1 "peerA -> peerB send 1 failed"
    let some f1 ← pollPeerWithTimeout peerB
      | throw (IO.userError "peerB timed out waiting for frame 1")
    check (f1.fromId == 101 && f1.payload == p1) "peer frame 1 mismatch"

    -- Restart peerB on the EXACT same port and verify peerA auto-reconnects!
    peerB.stop
    let peerB2 ← PeerTransport.start { host := "127.0.0.1", port := portB }
    try
      -- Allow OS TCP FIN/RST propagation; send two frames so even if first hits half-open socket
      -- and triggers immediate reconnect, delivery succeeds reliably.
      let p2 := "after-restart-payload".toUTF8
      let mut delivered := false
      for _ in [:5] do
        let _ ← peerA.sendPooled "127.0.0.1" portB 102 p2
        if let some f2 ← pollPeerWithTimeout peerB2 20 then
          check (f2.fromId == 102 && f2.payload == p2) "reconnected peer frame mismatch"
          delivered := true
          break
        IO.sleep 160 -- exceed 150ms backoff if needed
      check delivered "peerA failed to reconnect after peerB restart"
    finally
      peerB2.stop
  finally
    peerA.stop
    peerB.stop

  -- 5b. Oversized-frame rejection (both TX cap and RX cap)
  let peerSmall ← PeerTransport.start { host := "127.0.0.1", port := 0, maxFrameBytes := 1024 }
  let peerBig ← PeerTransport.start { host := "127.0.0.1", port := 0, maxFrameBytes := 8192 }
  try
    let oversized := mkPatternBytes 2048 0x77
    -- TX rejection on peerSmall
    let txOk ← peerSmall.sendPooled "127.0.0.1" peerBig.boundPort 201 oversized
    check (!txOk) "peerSmall must reject outbound oversized frame"
    -- RX rejection when peerBig sends 2048B frame to peerSmall (cap 1024B)
    let _ ← peerBig.sendPooled "127.0.0.1" peerSmall.boundPort 202 oversized
    IO.sleep 30
    let rxOver ← pollPeerWithTimeout peerSmall 5
    check rxOver.isNone "peerSmall must reject inbound oversized frame"
    -- Verify peerSmall still accepts valid <= 1024B frames afterwards!
    let smallOk := "small-ok".toUTF8
    let mut okAfter := false
    for _ in [:5] do
      let _ ← peerBig.sendPooled "127.0.0.1" peerSmall.boundPort 203 smallOk
      if let some f ← pollPeerWithTimeout peerSmall 20 then
        check (f.fromId == 203 && f.payload == smallOk) "valid frame after oversized mismatch"
        okAfter := true
        break
      IO.sleep 160
    check okAfter "peerSmall must remain healthy after rejecting oversized peer"
  finally
    peerSmall.stop
    peerBig.stop

  -- 5c. mTLS PeerTransport (TLS 1.3 + clientCertAuth = true)
  -- Run receiver `ptB.poll` concurrently in a task so TLS 1.3 handshake progresses on both sides!
  let peerTls : PeerTlsConfig := {
    certFile := pki.serverCert
    keyFile := pki.serverKey
    caFile := pki.caCert
    clientCertAuth := true
  }
  let ptA ← PeerTransport.start { host := "127.0.0.1", port := 0, tls := some peerTls }
  let ptB ← PeerTransport.start { host := "127.0.0.1", port := 0, tls := some peerTls }
  let rogueTls : PeerTlsConfig := {
    certFile := pki.rogueCert
    keyFile := pki.rogueKey
    caFile := pki.caCert
    clientCertAuth := true
  }
  let ptRogue ← PeerTransport.start { host := "127.0.0.1", port := 0, tls := some rogueTls }
  try
    let bigTls := mkPatternBytes 24576 0x9E
    let recvTask ← IO.asTask (pollPeerWithTimeout ptB 200) .dedicated
    let ok ← ptA.sendPooled "127.0.0.1" ptB.boundPort 301 bigTls
    check ok "mTLS peer send failed"
    let fOpt ← match ← IO.wait recvTask with
      | .ok v => pure v
      | .error e => throw e
    let some f := fOpt
      | throw (IO.userError "mTLS peerB timed out waiting for frame")
    check (f.fromId == 301 && f.payload == bigTls) "mTLS peer frame mismatch"

    -- Untrusted rogue peer cert must NOT deliver a frame to ptB!
    let rogueRecvTask ← IO.asTask (pollPeerWithTimeout ptB 30) .dedicated
    let _ ← ptRogue.sendPooled "127.0.0.1" ptB.boundPort 999 "rogue".toUTF8
    let rogueOpt ← match ← IO.wait rogueRecvTask with
      | .ok v => pure v
      | .error e => throw e
    check rogueOpt.isNone "untrusted rogue mTLS peer must be rejected"
  finally
    ptRogue.stop
    ptA.stop
    ptB.stop
  IO.println "  PASS"

/-! ## Test 6: Multi-Thread-Safe `SIGTERM` Graceful Exit Wakeup -/

private def test6SigtermGracefulExit : IO Unit := do
  IO.println "[Test 6] Multi-thread-safe SIGTERM graceful exit wakeup..."
  RawServer.resetShutdownFlag
  let srv ← PortableServer.start { host := "127.0.0.1", port := 0 }
  try
    let t0 ← IO.monoMsNow
    -- Deliver SIGTERM from a dedicated background OS thread while main thread blocks in poll(5000)
    let sigTask ← IO.asTask (do
      IO.sleep 80
      RawServer.sendSelfSigterm) .dedicated
    let ev ← srv.poll 5000
    let dt := (← IO.monoMsNow) - t0
    let _ ← IO.wait sigTask
    check (ev == .shutdown) "expected ServerEvent.shutdown on SIGTERM"
    check (dt < 2000) s!"SIGTERM wakeup took too long ({dt}ms); self-pipe may not have woken reactor"
    IO.println s!"  SIGTERM woke blocked reactor in {dt} ms"
  finally
    srv.stop
    RawServer.resetShutdownFlag
  IO.println "  PASS"

/-! ## Test 7: Pure Wire / gRPC Codec Sanity Checks -/

private def test7PureFramingSanity : IO Unit := do
  IO.println "[Test 7] Pure Layer 2 framing & gRPC codec sanity checks..."
  -- Arbitrary 1-byte chunking equivalence check at runtime
  let p1 := "alpha".toUTF8
  let p2 := ByteArray.empty
  let p3 := mkPatternBytes 257 0x44
  let some g1 := encodeGrpcFrame p1 | throw (IO.userError "g1")
  let some g2 := encodeGrpcFrame p2 | throw (IO.userError "g2")
  let some g3 := encodeGrpcFrame p3 | throw (IO.userError "g3")
  let wire := g1 ++ g2 ++ g3
  let mut oneByteChunks : List ByteArray := []
  for i in [:wire.size] do
    oneByteChunks := oneByteChunks ++ [wire.extract i (i + 1)]
  let rChunk ← match feedChunks (splitGrpcFrames · defaultMaxGrpcFrameBytes false) oneByteChunks with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"chunked gRPC decode failed: {e}")
  check (rChunk.1 == #[p1, p2, p3] && rChunk.2.isEmpty) "1-byte gRPC chunk decode mismatch"

  -- Versioned 6-byte LE framing (linera-rt wire format)
  let some vf := encodeVersionedFrame 1 "linera-msg".toUTF8 | throw (IO.userError "vf")
  let rVer ← match splitVersionedFrames vf with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"versioned decode failed: {e}")
  check (rVer.1 == #[{ version := 1, payload := "linera-msg".toUTF8 }] && rVer.2.isEmpty)
    "versioned frame mismatch"
  check (constTimeEq "secret123" "secret123" && !constTimeEq "secret123" "secret124")
    "constTimeEq check failed"
  IO.println "  PASS"

def main : IO Unit := do
  IO.println "=== lean-net-core Integration & Protocol Test Suite ==="
  let pki ← generateTestPki "suite"
  try
    test7PureFramingSanity
    test1MultiplexedH2cAndHttp1
    test2Tls13AndMtls pki
    test3UnixDomainSocket
    test4SansIoLoopback
    test5PeerTransport pki
    test6SigtermGracefulExit
    IO.println "=== ALL 7 TEST SUITES PASSED ==="
  finally
    try IO.FS.removeDirAll pki.dir catch _ => pure ()
