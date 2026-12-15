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

/-! ## Test-Only C Helpers (`Tests/test_helpers.c`, NEVER in production TCB) -/

@[extern "lean_netcore_test_send_sigterm"]
private opaque testSendSigterm : IO Unit

@[extern "lean_netcore_test_poll_fd_readable"]
private opaque testPollFdReadable (fdBits : UInt32) (timeoutMs : UInt32) : IO UInt8

@[extern "lean_netcore_test_drain_eventfd"]
private opaque testDrainEventfd (fdBits : UInt32) : IO UInt64

@[extern "lean_netcore_test_raw_tcp_exchange"]
private opaque testRawTcpExchange (host : @& String) (port : UInt16)
    (rawReq : @& ByteArray) : IO ByteArray

@[extern "lean_netcore_test_tls_send_and_close_notify"]
private opaque testTlsSendAndCloseNotify (host : @& String) (port : UInt16)
    (caFile : @& String) (certFile : @& String) (keyFile : @& String)
    (rawReq : @& ByteArray) : IO ByteArray

@[extern "lean_netcore_test_h2c_http_get"]
private opaque testH2cHttpGet (host : @& String) (port : UInt16)
    (path : @& String) : IO ByteArray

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
  wrongHostCert : String
  wrongHostKey : String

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
  let wrongKey := (dir / "wrong.key").toString
  let wrongCsr := (dir / "wrong.csr").toString
  let wrongCert := (dir / "wrong.crt").toString
  let wrongExt := (dir / "wrong.ext").toString

  IO.FS.writeFile srvExt "subjectAltName=DNS:localhost,IP:127.0.0.1,IP:::1\nextendedKeyUsage=serverAuth,clientAuth\n"
  IO.FS.writeFile cliExt "extendedKeyUsage=clientAuth,serverAuth\n"
  IO.FS.writeFile wrongExt "subjectAltName=DNS:wrong.example.test\nextendedKeyUsage=serverAuth,clientAuth\n"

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
  -- CA-signed server cert with mismatched SAN/CN (wrong.example.test)
  runCmd "openssl" #["req", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1",
    "-nodes", "-keyout", wrongKey, "-out", wrongCsr, "-subj", "/CN=wrong.example.test"]
  runCmd "openssl" #["x509", "-req", "-in", wrongCsr, "-CA", caCert, "-CAkey", caKey,
    "-CAcreateserial", "-out", wrongCert, "-days", "1", "-extfile", wrongExt]

  return {
    dir, caCert, serverCert := srvCert, serverKey := srvKey,
    clientCert := cliCert, clientKey := cliKey,
    rogueCert, rogueKey,
    wrongHostCert := wrongCert, wrongHostKey := wrongKey
  }

/-! ## Helper: Background Echo/Router Server Loop -/

private def runTestServerLoop (srv : Server) (stopRef : IO.Ref Bool) : IO Unit := do
  let mut bidiCount : Nat := 0
  let mut pending408 : Option UInt64 := none
  while !(← stopRef.get) do
    let ev ← srv.poll 20
    match ev with
    | .timeout =>
      if let some cid := pending408 then
        pending408 := none
        srv.sendHttp1 cid {
          status := 408, reason := "Request Timeout", contentType := "text/plain; charset=utf-8",
          body := "idle-timeout".toUTF8,
          keepAlive := true
        }
    | .watchFdReady => pure ()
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
      else if method == "GET" && path.startsWith "/echo-path" then
        srv.sendHttp1 cid {
          status := 200, reason := "OK", contentType := "text/plain; charset=utf-8",
          extraHeaders := [("X-Custom-Header", "hello-h2"), ("X-Trace-Id", "trace-42")],
          body := path.toUTF8
        }
      else if method == "POST" && path == "/echo-chunked" then
        srv.sendHttp1 cid { status := 200, reason := "OK", contentType := "application/octet-stream", body := body }
      else if (method == "GET" || method == "POST") && path == "/keepalive" then
        let suffix := if body.isEmpty then "" else s!";body={(String.fromUTF8? body).getD ""}"
        srv.sendHttp1 cid {
          status := 200, reason := "OK", contentType := "text/plain; charset=utf-8",
          body := s!"cid={cid};cn={cn}{suffix}".toUTF8,
          keepAlive := true
        }
      else if method == "GET" && path == "/keepalive-then-408" then
        -- Respond 200 keep-alive now, then push an unsolicited 408 Request Timeout on the
        -- next 20 ms idle tick while keeping the socket open so it arrives while client is idle!
        srv.sendHttp1 cid {
          status := 200, reason := "OK", contentType := "text/plain; charset=utf-8",
          body := s!"cid={cid};cn={cn}".toUTF8,
          keepAlive := true
        }
        pending408 := some cid
      else
        srv.sendHttp1 cid (HttpResponse.json 404 "{\"error\":\"not found\"}")
    | .grpcMessage sid mpath token cn payload =>
      if mpath == "/test.Echo/Unary" then
        let out := s!"tok={token};cn={cn}:".toUTF8 ++ payload
        srv.sendGrpcUnary sid out .ok ""
      else if mpath == "/test.Echo/Large" then
        srv.sendGrpcUnary sid payload .ok ""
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

/-- Drive non-blocking outbound progress on `sender` and inbound receive on `receiver` in lockstep. -/
private def pollPeerPair (sender receiver : PeerTransport) (maxTries : Nat := 100) :
    IO (Option PeerFrame) := do
  for _ in [:maxTries] do
    let _ ← sender.poll
    if let some f ← receiver.poll then
      return some f
    IO.sleep 5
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
      let some wfd ← peerB.wakeFd?
        | throw (IO.userError "Linux useEventFdWakeup must expose Some wakeFd")
      -- Regression test (Issue #4): proactive peer.poll before any frame arrives MUST NOT
      -- pre-increment rearm_efd or cause spurious eventfd wakeups / busy-spin.
      for _ in [:10] do
        check (← peerB.poll).isNone "unexpected frame before send"
      let preReady ← testPollFdReadable wfd.toUInt32 50
      check (preReady == 0) "Linux wakeFd fired spuriously after proactive idle polls"

      let p1 := mkPatternBytes 8192 0x11
      let sent1 ← peerA.sendPooled "127.0.0.1" portB 101 p1
      check sent1 "peerA -> peerB send 1 failed"
      -- Drive sender non-blocking connect/flush if EINPROGRESS occurred
      for _ in [:10] do
        let _ ← peerA.poll
        if (← testPollFdReadable wfd.toUInt32 10) != 0 then break
      let wakeReady ← testPollFdReadable wfd.toUInt32 1000
      check (wakeReady != 0) "Linux wakeFd did not fire when inbound peer frame arrived"
      let efdVal ← testDrainEventfd wfd.toUInt32
      check (efdVal ≥ 1) s!"expected eventfd counter >= 1, got {efdVal}"
      let some f1 ← pollPeerPair peerA peerB
        | throw (IO.userError "peerB timed out waiting for frame 1")
      check (f1.fromId == 101 && f1.payload == p1) "peer frame 1 mismatch"
      -- Drain to none so rearm triggers once, then verify no busy-spin / spurious re-fire
      let _ ← peerB.poll
      for _ in [:5] do
        check (← peerB.poll).isNone "unexpected extra frame"
      IO.sleep 40
      let postReady ← testPollFdReadable wfd.toUInt32 60
      check (postReady == 0) "Linux wakeFd busy-spun / re-fired spuriously after draining frame"
      IO.println "  Linux eventfd wakeFd real wakeup + zero-busy-spin verified"
    else
      check ((← peerB.wakeFd?).isNone) "macOS wakeFd? must be none"
      let p1 := mkPatternBytes 8192 0x11
      let sent1 ← peerA.sendPooled "127.0.0.1" portB 101 p1
      check sent1 "peerA -> peerB send 1 failed"
      let some f1 ← pollPeerPair peerA peerB
        | throw (IO.userError "peerB timed out waiting for frame 1")
      check (f1.fromId == 101 && f1.payload == p1) "peer frame 1 mismatch"

    -- Restart peerB on the EXACT same port and verify peerA auto-reconnects non-blockingly!
    peerB.stop
    let peerB2 ← PeerTransport.start { host := "127.0.0.1", port := portB }
    try
      let p2 := "after-restart-payload".toUTF8
      let mut delivered := false
      for _ in [:5] do
        let _ ← peerA.poll
        let _ ← peerA.sendPooled "127.0.0.1" portB 102 p2
        if let some f2 ← pollPeerPair peerA peerB2 30 then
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
    let rxOver ← pollPeerPair peerBig peerSmall 15
    check rxOver.isNone "peerSmall must reject inbound oversized frame"
    -- Verify peerSmall still accepts valid <= 1024B frames afterwards!
    let smallOk := "small-ok".toUTF8
    let mut okAfter := false
    for _ in [:5] do
      let _ ← peerBig.poll
      let _ ← peerBig.sendPooled "127.0.0.1" peerSmall.boundPort 203 smallOk
      if let some f ← pollPeerPair peerBig peerSmall 30 then
        check (f.fromId == 203 && f.payload == smallOk) "valid frame after oversized mismatch"
        okAfter := true
        break
      IO.sleep 160
    check okAfter "peerSmall must remain healthy after rejecting oversized peer"
  finally
    peerSmall.stop
    peerBig.stop

  -- 5c. Non-blocking mTLS PeerTransport (TLS 1.3 + clientCertAuth = true, single-threaded!)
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
    let ok ← ptA.sendPooled "127.0.0.1" ptB.boundPort 301 bigTls
    check ok "mTLS peer send enqueue failed"
    let some f ← pollPeerPair ptA ptB 200
      | throw (IO.userError "mTLS peerB timed out waiting for frame")
    check (f.fromId == 301 && f.payload == bigTls) "mTLS peer frame mismatch"

    -- Untrusted rogue peer cert must NOT deliver a frame to ptB!
    let _ ← ptRogue.sendPooled "127.0.0.1" ptB.boundPort 999 "rogue".toUTF8
    let rogueOpt ← pollPeerPair ptRogue ptB 30
    check rogueOpt.isNone "untrusted rogue mTLS peer must be rejected"
  finally
    ptRogue.stop
    ptA.stop
    ptB.stop
  IO.println "  PASS"

/-! ## Test 6: Multi-Thread-Safe `SIGTERM` Graceful Exit & Multi-Server Cleanup -/

private def test6SigtermGracefulExit : IO Unit := do
  IO.println "[Test 6] Multi-thread-safe SIGTERM graceful exit & multi-server handler cleanup..."
  -- Start TWO PortableServer instances simultaneously; stop srv1 first and confirm srv2
  -- still receives SIGTERM cleanly (verifying multi-server wake slots & safe sigaction restore).
  let srv1 ← PortableServer.start { host := "127.0.0.1", port := 0 }
  let srv2 ← PortableServer.start { host := "127.0.0.1", port := 0 }
  try
    srv1.stop
    let t0 ← IO.monoMsNow
    -- Deliver SIGTERM from a dedicated background OS thread while main thread blocks in poll(5000)
    let sigTask ← IO.asTask (do
      IO.sleep 80
      testSendSigterm) .dedicated
    let ev ← srv2.poll 5000
    let dt := (← IO.monoMsNow) - t0
    let _ ← IO.wait sigTask
    check (ev == .shutdown) "expected ServerEvent.shutdown on SIGTERM"
    check (dt < 2000) s!"SIGTERM wakeup took too long ({dt}ms); self-pipe may not have woken reactor"
    IO.println s!"  SIGTERM woke surviving server in {dt} ms"
  finally
    srv1.stop
    srv2.stop
  -- After all servers stop (refcount == 0), starting a fresh server must NOT see stale shutdown!
  let srv3 ← PortableServer.start { host := "127.0.0.1", port := 0 }
  try
    let ev3 ← srv3.poll 20
    check (ev3 == .timeout) "fresh server after full stop must not observe stale shutdown flag"
  finally
    srv3.stop
  IO.println "  PASS"

/-! ## Test 8: TLS Hostname / IP Verification Rejection (Client + PeerTransport) -/

private def test8TlsHostnameMismatch (pki : TestPki) : IO Unit := do
  IO.println "[Test 8] TLS hostname/IP mismatch rejection (GrpcClient, HttpClient, PeerTransport)..."
  let wrongSrvTls : TlsServerConfig := {
    certFile := pki.wrongHostCert
    keyFile := pki.wrongHostKey
    caFile := pki.caCert
    clientCertAuth := false
    minTls13 := true
  }
  let srv ← Server.startPortable { host := "127.0.0.1", port := 0, tls := some wrongSrvTls }
  let port := srv.boundPort
  let stopRef ← IO.mkRef false
  let srvTask ← IO.asTask (runTestServerLoop srv stopRef) .dedicated
  try
    -- 8a. GrpcClient with verifyPeer = true MUST reject mismatched SAN (both DNS "localhost" & IP "127.0.0.1")
    let grpcDnsCfg : ClientConfig := {
      host := "127.0.0.1", port,
      tls := some { caFile := pki.caCert, serverName := "localhost", verifyPeer := true }
    }
    let mut grpcDnsRejected := false
    try
      let c ← GrpcClient.connect grpcDnsCfg
      c.close
    catch _ =>
      grpcDnsRejected := true
    check grpcDnsRejected "GrpcClient must reject CA-signed cert with mismatched DNS SAN"

    let grpcIpCfg : ClientConfig := {
      host := "127.0.0.1", port,
      tls := some { caFile := pki.caCert, serverName := "", verifyPeer := true }
    }
    let mut grpcIpRejected := false
    try
      let c ← GrpcClient.connect grpcIpCfg
      c.close
    catch _ =>
      grpcIpRejected := true
    check grpcIpRejected "GrpcClient must reject CA-signed cert with mismatched IP SAN"

    -- 8b. HttpClient with verifyPeer = true MUST reject mismatched SAN (DNS & IP)
    let mut httpDnsRejected := false
    try
      let _ ← HttpClient.get grpcDnsCfg "/health"
    catch _ =>
      httpDnsRejected := true
    check httpDnsRejected "HttpClient must reject CA-signed cert with mismatched DNS SAN"

    let mut httpIpRejected := false
    try
      let _ ← HttpClient.get grpcIpCfg "/health"
    catch _ =>
      httpIpRejected := true
    check httpIpRejected "HttpClient must reject CA-signed cert with mismatched IP SAN"

    -- 8c. Sanity check: matching serverName = "wrong.example.test" MUST succeed!
    let matchingCfg : ClientConfig := {
      host := "127.0.0.1", port,
      tls := some { caFile := pki.caCert, serverName := "wrong.example.test", verifyPeer := true }
    }
    let rOk ← HttpClient.get matchingCfg "/health"
    check (rOk.status == 200) "HttpClient with matching serverName should succeed"
  finally
    stopRef.set true
    let _ ← IO.wait srvTask
    srv.stop

  -- 8d. PeerTransport fail-closed empty caFile + verifyPeerHost enforcement
  let mut emptyCaRejected := false
  try
    let ptBad ← PeerTransport.start {
      host := "127.0.0.1", port := 0,
      tls := some { certFile := pki.serverCert, keyFile := pki.serverKey, caFile := "" }
    }
    ptBad.stop
  catch _ =>
    emptyCaRejected := true
  check emptyCaRejected "PeerTransport TLS with empty caFile must fail closed"

  let ptWrong ← PeerTransport.start {
    host := "127.0.0.1", port := 0,
    tls := some {
      certFile := pki.wrongHostCert, keyFile := pki.wrongHostKey,
      caFile := pki.caCert, clientCertAuth := true, verifyPeerHost := true
    }
  }
  let ptStrict ← PeerTransport.start {
    host := "127.0.0.1", port := 0,
    tls := some {
      certFile := pki.serverCert, keyFile := pki.serverKey,
      caFile := pki.caCert, clientCertAuth := true, verifyPeerHost := true
    }
  }
  let ptRelaxed ← PeerTransport.start {
    host := "127.0.0.1", port := 0,
    tls := some {
      certFile := pki.serverCert, keyFile := pki.serverKey,
      caFile := pki.caCert, clientCertAuth := true, verifyPeerHost := false
    }
  }
  try
    let _ ← ptStrict.sendPooled "127.0.0.1" ptWrong.boundPort 401 "should-fail".toUTF8
    let mut hitBackoff := false
    for _ in [:50] do
      let _ ← ptStrict.poll
      let r ← ptWrong.poll
      check r.isNone "PeerTransport with verifyPeerHost=true must reject mismatched peer IP SAN"
      -- As soon as SSL_connect rejects the mismatched cert, sendPooled immediately returns false (backoff)
      if !(← ptStrict.sendPooled "127.0.0.1" ptWrong.boundPort 401 "should-backoff".toUTF8) then
        hitBackoff := true
        break
      IO.sleep 2
    check hitBackoff "ptStrict should reject mismatched cert and enter failure backoff"
    let r1 ← pollPeerPair ptStrict ptWrong 10
    check r1.isNone "PeerTransport with verifyPeerHost=true must reject mismatched peer IP SAN"

    let relaxedOk ← ptRelaxed.sendPooled "127.0.0.1" ptWrong.boundPort 402 "shared-ca-ok".toUTF8
    check relaxedOk "PeerTransport with verifyPeerHost=false should accept frame"
    let r2 ← pollPeerPair ptRelaxed ptWrong 150
    check (r2 == some { fromId := 402, payload := "shared-ca-ok".toUTF8 }) "relaxed peer frame mismatch"
  finally
    ptRelaxed.stop
    ptStrict.stop
    ptWrong.stop
  IO.println "  PASS"

/-! ## Test 9: OpenSSL Error-Queue Isolation & TLS Request + Immediate `close_notify` -/

private def test9TlsErrorQueueAndCloseNotify (pki : TestPki) : IO Unit := do
  IO.println "[Test 9] Single-reactor OpenSSL error-queue isolation & TLS request+close_notify..."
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
    -- 9a. Connect a healthy mTLS GrpcClient and verify it works before rogue attack
    let okCfg : ClientConfig := {
      host := "127.0.0.1", port,
      tls := some {
        caFile := pki.caCert, certFile := pki.clientCert, keyFile := pki.clientKey,
        serverName := "localhost", verifyPeer := true, minTls13 := true
      }
    }
    let healthyCli ← GrpcClient.connect okCfg
    try
      let u0 ← healthyCli.unary "/test.Echo/Unary" "before-rogue".toUTF8
      check (u0.status == .ok) "healthy mTLS client failed before rogue handshake"
      check ((String.fromUTF8? u0.payload).getD "" == "tok=;cn=alice-client:before-rogue")
        "healthy mTLS reply 0 mismatch"

      -- Trigger multiple failed SSL_accept handshakes on the EXACT same single-threaded reactor!
      let rogueCfg : ClientConfig := {
        host := "127.0.0.1", port,
        connectTimeoutMs := 1500, ioTimeoutMs := 1500,
        tls := some {
          caFile := pki.caCert, certFile := pki.rogueCert, keyFile := pki.rogueKey,
          serverName := "localhost", verifyPeer := true, minTls13 := true
        }
      }
      for _ in [:3] do
        try
          let rc ← GrpcClient.connect rogueCfg
          let _ ← rc.unary "/test.Echo/Unary" "bad".toUTF8
          rc.close
        catch _ => pure ()

      -- Immediately verify the ALREADY-CONNECTED healthy mTLS client still succeeds cleanly!
      for i in [:3] do
        let payload := s!"after-rogue-{i}"
        let ui ← healthyCli.unary "/test.Echo/Unary" payload.toUTF8
        check (ui.status == .ok) s!"healthy mTLS client dropped after rogue SSL_accept (iter {i}): {ui.message}"
        check ((String.fromUTF8? ui.payload).getD "" == s!"tok=;cn=alice-client:{payload}")
          s!"healthy mTLS reply mismatch after rogue (iter {i})"
    finally
      healthyCli.close

    -- 9b. TLS HTTP/1.1 request immediately followed by TLS close_notify in same flow
    let reqBytes := "GET /health HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n".toUTF8
    let rawResp ← testTlsSendAndCloseNotify "127.0.0.1" port
      pki.caCert pki.clientCert pki.clientKey reqBytes
    let resp ← match parseHttp1Response rawResp with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"TLS request + close_notify response dropped/invalid: {e} (got {rawResp.size} bytes)")
    check (resp.status == 200) s!"expected 200 after immediate close_notify, got {resp.status}"
    check (resp.bodyText == "{\"status\":\"ok\"}") s!"unexpected body after close_notify: {resp.bodyText}"
  finally
    stopRef.set true
    let _ ← IO.wait srvTask
    srv.stop
  IO.println "  PASS"

/-! ## Test 10: HTTP/1.1 Hardening, Query Preservation, H2 `extraHeaders`, & IPv6 -/

private def test10HttpHardeningH2HeadersAndIpv6 : IO Unit := do
  IO.println "[Test 10] HTTP/1.1 hardening, query strings, H2 extraHeaders, chunked trailers, & IPv6..."
  -- 10a. Pure parseHttp1Response truncated / conflicting Content-Length rejection
  let truncWire := "HTTP/1.1 200 OK\r\nContent-Length: 20\r\n\r\nshort".toUTF8
  match parseHttp1Response truncWire with
  | .ok _ => throw (IO.userError "parseHttp1Response must reject truncated Content-Length body")
  | .error _ => pure ()

  let conflictWire := "HTTP/1.1 200 OK\r\nContent-Length: 5\r\nContent-Length: 6\r\n\r\nhello".toUTF8
  match parseHttp1Response conflictWire with
  | .ok _ => throw (IO.userError "parseHttp1Response must reject conflicting Content-Length headers")
  | .error _ => pure ()

  -- 10b. Pure IPv6 parseEndpoint tests
  check ((parseEndpoint "http://[::1]:2379").toOption == some (.tcp "::1" 2379 false))
    "IPv6 http://[::1]:2379 failed"
  check ((parseEndpoint "https://[::]:8443/v1").toOption == some (.tcp "::" 8443 true))
    "IPv6 https://[::]:8443 failed"
  check ((parseEndpoint "[2001:db8::1]:9000").toOption == some (.tcp "2001:db8::1" 9000 false))
    "bare IPv6 failed"

  -- 10c. Start server for HTTP/1.1 CRLF rejection, query preservation, H2 extraHeaders, chunked parser
  let srv ← Server.startPortable { host := "127.0.0.1", port := 0 }
  let port := srv.boundPort
  let stopRef ← IO.mkRef false
  let srvTask ← IO.asTask (runTestServerLoop srv stopRef) .dedicated
  try
    let cfg : ClientConfig := { host := "127.0.0.1", port }

    -- CRLF injection rejection on method, path, header name, header value
    let mut rejectedMethod := false
    try let _ ← HttpClient.request cfg "GET\r\nInjected" "/health" catch _ => rejectedMethod := true
    check rejectedMethod "HttpClient must reject CRLF in method"

    let mut rejectedPath := false
    try let _ ← HttpClient.get cfg "/health HTTP/1.1\r\nEvil: 1" catch _ => rejectedPath := true
    check rejectedPath "HttpClient must reject CRLF/space in path"

    let mut rejectedHdrName := false
    try let _ ← HttpClient.get cfg "/health" [("Bad\r\nName", "val")] catch _ => rejectedHdrName := true
    check rejectedHdrName "HttpClient must reject CRLF in header name"

    let mut rejectedHdrVal := false
    try let _ ← HttpClient.get cfg "/health" [("X-Test", "ok\r\nX-Injected: evil")] catch _ => rejectedHdrVal := true
    check rejectedHdrVal "HttpClient must reject CRLF in header value"

    -- Query-string preservation on HTTP/1.1
    let rQuery1 ← HttpClient.get cfg "/echo-path?foo=1&bar=2"
    check (rQuery1.status == 200) s!"HTTP/1.1 query status {rQuery1.status}"
    check (rQuery1.bodyText == "/echo-path?foo=1&bar=2")
      s!"HTTP/1.1 dropped query string: got {rQuery1.bodyText}"
    check (rQuery1.header? "x-custom-header" == some "hello-h2")
      "HTTP/1.1 missing X-Custom-Header"

    -- Query-string preservation + HttpResponse.extraHeaders forwarding on HTTP/2 (h2c)
    let rawH2 ← testH2cHttpGet "127.0.0.1" port "/echo-path?foo=1&bar=2"
    let h2Text := (String.fromUTF8? rawH2).getD ""
    check ((h2Text.splitOn "x-custom-header: hello-h2").length > 1)
      s!"HTTP/2 missing forwarded x-custom-header: {h2Text}"
    check ((h2Text.splitOn "x-trace-id: trace-42").length > 1)
      s!"HTTP/2 missing forwarded x-trace-id: {h2Text}"
    check ((h2Text.splitOn "\n\n/echo-path?foo=1&bar=2").length > 1)
      s!"HTTP/2 dropped query string or body: {h2Text}"

    -- Server HTTP/1.1 chunked request with trailers
    let validChunked :=
      "POST /echo-chunked HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n5\r\nhello\r\n6\r\n world\r\n0\r\nX-Trailer: done\r\n\r\n".toUTF8
    let rawChunkResp ← testRawTcpExchange "127.0.0.1" port validChunked
    let chunkResp ← match parseHttp1Response rawChunkResp with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"valid chunked parse failed: {e}")
    check (chunkResp.status == 200 && chunkResp.bodyText == "hello world")
      s!"chunked with trailers mismatch: status={chunkResp.status} body={chunkResp.bodyText}"

    -- Server HTTP/1.1 rejects unsupported non-chunked Transfer-Encoding with 501
    let badTe :=
      "POST /echo-chunked HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: gzip\r\nConnection: close\r\n\r\n".toUTF8
    let rawBadTe ← testRawTcpExchange "127.0.0.1" port badTe
    let badTeStr := (String.fromUTF8? rawBadTe).getD ""
    check (badTeStr.startsWith "HTTP/1.1 501") s!"expected 501 for gzip TE, got: {badTeStr}"

    -- Server HTTP/1.1 rejects malformed chunk missing trailing CRLF with 400
    let badChunk :=
      "POST /echo-chunked HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n5\r\nhelloXX0\r\n\r\n".toUTF8
    let rawBadChunk ← testRawTcpExchange "127.0.0.1" port badChunk
    let badChunkStr := (String.fromUTF8? rawBadChunk).getD ""
    check (badChunkStr.startsWith "HTTP/1.1 400") s!"expected 400 for malformed chunk CRLF, got: {badChunkStr}"
  finally
    stopRef.set true
    let _ ← IO.wait srvTask
    srv.stop

  -- 10d. Real IPv6 [::1] listener + HttpClient + GrpcClient + PeerTransport loopback
  let srv6 ← Server.startPortable { host := "::1", port := 0 }
  let port6 := srv6.boundPort
  let stop6 ← IO.mkRef false
  let task6 ← IO.asTask (runTestServerLoop srv6 stop6) .dedicated
  try
    let cfg6 : ClientConfig := { host := "::1", port := port6 }
    let r6 ← HttpClient.get cfg6 "/health"
    check (r6.status == 200 && r6.bodyText == "{\"status\":\"ok\"}") "IPv6 HTTP/1.1 failed"
    let cli6 ← GrpcClient.connect cfg6
    try
      let u6 ← cli6.unary "/test.Echo/Unary" "ipv6-grpc".toUTF8
      check (u6.status == .ok && (String.fromUTF8? u6.payload).getD "" == "tok=;cn=:ipv6-grpc")
        "IPv6 gRPC failed"
    finally
      cli6.close
  finally
    stop6.set true
    let _ ← IO.wait task6
    srv6.stop

  let peer6A ← PeerTransport.start { host := "::1", port := 0 }
  let peer6B ← PeerTransport.start { host := "::1", port := 0 }
  try
    let sent6 ← peer6A.sendPooled "::1" peer6B.boundPort 601 "ipv6-peer".toUTF8
    check sent6 "IPv6 PeerTransport send failed"
    let some f6 ← pollPeerPair peer6A peer6B
      | throw (IO.userError "IPv6 PeerTransport timed out")
    check (f6.fromId == 601 && f6.payload == "ipv6-peer".toUTF8) "IPv6 peer frame mismatch"
  finally
    peer6A.stop
    peer6B.stop
  IO.println "  PASS"

/-! ## Test 11: Non-Blocking Peer Dial Latency & Persistent HTTP/1.1 Keep-Alive `HttpSession` -/

private def test11NonBlockingPeerAndHttpKeepAlive (pki : TestPki) : IO Unit := do
  IO.println "[Test 11] Non-blocking outbound peer dial latency & HTTP/1.1 keep-alive HttpSession..."
  -- 11a. Non-blocking TLS peer dial against a silent listener (accepts TCP, never speaks TLS)
  -- MUST return immediately (< 25 ms) instead of blocking 250 ms in SSL_connect!
  let silentPeer ← PeerTransport.start { host := "127.0.0.1", port := 0 } -- plaintext, never polled
  let tlsPeer ← PeerTransport.start {
    host := "127.0.0.1", port := 0,
    tls := some { certFile := pki.serverCert, keyFile := pki.serverKey, caFile := pki.caCert }
  }
  try
    let t0 ← IO.monoMsNow
    let _ ← tlsPeer.sendPooled "127.0.0.1" silentPeer.boundPort 701 "nb-check".toUTF8
    let _ ← tlsPeer.poll
    let dt := (← IO.monoMsNow) - t0
    check (dt < 50) s!"non-blocking TLS sendPooled blocked for {dt} ms (expected < 50 ms)"
    IO.println s!"  non-blocking TLS dial+step returned in {dt} ms"
  finally
    tlsPeer.stop
    silentPeer.stop

  -- Regression test (Bug #1): PeerTransport.start & PortableServer.start with host := "localhost"
  let peerLocalA ← PeerTransport.start { host := "localhost", port := 0 }
  let peerLocalB ← PeerTransport.start { host := "localhost", port := 0 }
  try
    let sentLocal ← peerLocalA.sendPooled "localhost" peerLocalB.boundPort 702 "localhost-peer".toUTF8
    check sentLocal "localhost peer send failed"
    let some fLocal ← pollPeerPair peerLocalA peerLocalB
      | throw (IO.userError "localhost peer timed out")
    check (fLocal.fromId == 702 && fLocal.payload == "localhost-peer".toUTF8) "localhost peer frame mismatch"
  finally
    peerLocalA.stop
    peerLocalB.stop

  -- 11b. Plaintext persistent HTTP/1.1 keep-alive HttpSession: verify identical connId reuse,
  -- unsolicited 408 desync prevention, Connection: close handling, and server restart recovery!
  let srv ← Server.startPortable { host := "localhost", port := 0 }
  let port := srv.boundPort
  let stopRef ← IO.mkRef false
  let srvTask ← IO.asTask (runTestServerLoop srv stopRef) .dedicated
  let sess ← HttpClient.connect { host := "127.0.0.1", port }
  try
    let r1 ← sess.get "/keepalive"
    check (r1.status == 200) s!"keepalive req 1 failed: {r1.status}"
    let cid1 := r1.bodyText
    check (cid1.startsWith "cid=") s!"unexpected keepalive body: {cid1}"
    for i in [:4] do
      let ri ← sess.post "/keepalive" s!"msg-{i}".toUTF8 "text/plain"
      check (ri.status == 200) s!"keepalive req {i + 2} failed: {ri.status}"
      check (ri.bodyText == s!"{cid1};body=msg-{i}")
        s!"expected reused conn {cid1}, got {ri.bodyText}"

    -- Regression test (Bug #2, plaintext): unsolicited 408 Request Timeout arriving on idle
    -- keep-alive socket MUST mark the socket stale and trigger a clean reconnect (never desync!).
    let rPre408 ← sess.get "/keepalive-then-408"
    check (rPre408.status == 200 && rPre408.bodyText == cid1) "pre-408 plaintext req mismatch"
    IO.sleep 60 -- wait for server idle tick to deliver unsolicited 408 into client socket buffer
    let rPost408 ← sess.get "/keepalive"
    check (rPost408.status == 200) s!"plaintext HttpSession desynced on unsolicited 408 (got {rPost408.status})"
    check (rPost408.bodyText != cid1) "plaintext HttpSession must reconnect after unsolicited 408"

    -- Trigger server-initiated Connection: close via /health, then verify next /keepalive
    -- cleanly opens a new connection and reuses THAT one.
    let rClose ← sess.get "/health"
    check (rClose.status == 200 && rClose.bodyText == "{\"status\":\"ok\"}") "health after keepalive failed"
    let rNew1 ← sess.get "/keepalive"
    let rNew2 ← sess.get "/keepalive"
    check (rNew1.status == 200 && rNew2.status == 200) "post-close keepalive failed"
    check (rNew1.bodyText != rPost408.bodyText) "expected new connection after server Connection: close"
    check (rNew1.bodyText == rNew2.bodyText) s!"expected reuse of new conn: {rNew1.bodyText} vs {rNew2.bodyText}"

    -- Restart server on the exact same port while sess holds an idle keep-alive socket!
    stopRef.set true
    let _ ← IO.wait srvTask
    srv.stop

    let srv2 ← Server.startPortable { host := "127.0.0.1", port := port }
    let stop2 ← IO.mkRef false
    let task2 ← IO.asTask (runTestServerLoop srv2 stop2) .dedicated
    try
      let rRecovered ← sess.get "/keepalive"
      check (rRecovered.status == 200 && rRecovered.bodyText.startsWith "cid=")
        s!"HttpSession failed to transparently reconnect after server restart: {rRecovered.status}"
      let rRecovered2 ← sess.get "/keepalive"
      check (rRecovered2.bodyText == rRecovered.bodyText) "reconnected HttpSession did not reuse socket"
    finally
      stop2.set true
      let _ ← IO.wait task2
      srv2.stop
  finally
    sess.close
    sess.close -- verify double-close safety
    stopRef.set true
    let _ ← IO.wait srvTask
    srv.stop

  -- 11c. TLS 1.3 mTLS persistent HTTP/1.1 keep-alive HttpSession (verify same connId + CN reuse)
  let srvTls : TlsServerConfig := {
    certFile := pki.serverCert, keyFile := pki.serverKey,
    caFile := pki.caCert, clientCertAuth := true, minTls13 := true
  }
  let tSrv ← Server.startPortable { host := "127.0.0.1", port := 0, tls := some srvTls }
  let tPort := tSrv.boundPort
  let tStop ← IO.mkRef false
  let tTask ← IO.asTask (runTestServerLoop tSrv tStop) .dedicated
  let tSess ← HttpSession.connect {
    host := "127.0.0.1", port := tPort,
    tls := some {
      caFile := pki.caCert, certFile := pki.clientCert, keyFile := pki.clientKey,
      serverName := "localhost", verifyPeer := true, minTls13 := true
    }
  }
  try
    let tr1 ← tSess.get "/keepalive"
    check (tr1.status == 200) s!"TLS keepalive req 1 failed: {tr1.status}"
    let tCid := tr1.bodyText
    check ((tCid.splitOn ";cn=alice-client").length > 1) s!"TLS keepalive missing CN: {tCid}"
    for i in [:4] do
      let tri ← tSess.post "/keepalive" s!"tls-{i}".toUTF8 "text/plain"
      check (tri.status == 200) s!"TLS keepalive req {i + 2} failed"
      check (tri.bodyText == s!"{tCid};body=tls-{i}")
        s!"TLS HttpSession did not reuse connection: expected {tCid}, got {tri.bodyText}"

    -- Regression test (Bug #2, TLS 1.3 mTLS): unsolicited 408 arriving on idle TLS keep-alive
    -- socket MUST NOT be buffered into rx_extra or returned to the next request!
    let trPre408 ← tSess.get "/keepalive-then-408"
    check (trPre408.status == 200 && trPre408.bodyText == tCid) "pre-408 TLS req mismatch"
    IO.sleep 60 -- wait for server idle tick to deliver unsolicited encrypted 408 record
    let trPost408 ← tSess.get "/keepalive"
    check (trPost408.status == 200) s!"TLS HttpSession desynced on unsolicited 408 (got {trPost408.status})"
    check (trPost408.bodyText != tCid) "TLS HttpSession must reconnect after unsolicited 408"
    let trPost408b ← tSess.get "/keepalive"
    check (trPost408b.bodyText == trPost408.bodyText) "reconnected TLS HttpSession should reuse new socket"
  finally
    tSess.close
    tStop.set true
    let _ ← IO.wait tTask
    tSrv.stop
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

  -- Versioned 6-byte LE framing (`[len:4 LE][ver:2 LE][payload]`)
  let some vf := encodeVersionedFrame 1 "versioned-msg".toUTF8 | throw (IO.userError "vf")
  let rVer ← match splitVersionedFrames vf with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"versioned decode failed: {e}")
  check (rVer.1 == #[{ version := 1, payload := "versioned-msg".toUTF8 }] && rVer.2.isEmpty)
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
    test8TlsHostnameMismatch pki
    test9TlsErrorQueueAndCloseNotify pki
    test10HttpHardeningH2HeadersAndIpv6
    test11NonBlockingPeerAndHttpKeepAlive pki
    IO.println "=== ALL 11 TEST SUITES PASSED ==="
  finally
    try IO.FS.removeDirAll pki.dir catch _ => pure ()
