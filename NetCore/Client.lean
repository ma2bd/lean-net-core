import NetCore.Wire
import NetCore.Grpc
import NetCore.FFI

/-!
# Native HTTP/2 gRPC + HTTP/1.1 + TLS 1.3 / mTLS Client (`NetCore/Client.lean`)

Reusable non-blocking/synchronous `nghttp2` + OpenSSL 3 TLS 1.3 / mTLS client backed by
`c/net_client.c`, designed for:
- `linera-rt` proxy-to-shard gRPC & `EtcdConfigStore` HTTPS/HTTP requests
- `lean-etcd` leader forwarding, cluster clients, and benchmarks.

Supports:
- HTTP/2 gRPC over `h2c` (plaintext prior-knowledge), TLS 1.3 / mTLS (`ALPN h2`), and `unix://`.
- Unary gRPC calls (`GrpcClient.unary`), server-streaming, and full bidi-streaming
  (`GrpcClient.openStream` / `send` / `halfClose` / `recv` / `cancel`).
- Native HTTP/1.1 + TLS 1.3 / mTLS requests (`HttpClient.request`, `get`, `post`, `postJson`),
  supporting both `Content-Length` and `Transfer-Encoding: chunked` responses.
-/

namespace NetCore

open NetCore.Wire NetCore.Grpc NetCore.FFI

/-! ## Client Configuration -/

/-- TLS / mTLS configuration for outbound `GrpcClient` and `HttpClient` connections. -/
structure ClientTlsConfig where
  /-- Trusted server CA certificate PEM path (uses OS defaults if empty and `verifyPeer = true`). -/
  caFile : String := ""
  /-- Optional client certificate chain PEM path for mTLS. -/
  certFile : String := ""
  /-- Optional client private key PEM path for mTLS. -/
  keyFile : String := ""
  /-- Optional TLS SNI hostname (defaults to target `host`). -/
  serverName : String := ""
  /-- Verify the server certificate chain (default `true`). -/
  verifyPeer : Bool := true
  /-- Enforce TLS 1.3 minimum (`true`, default) or allow TLS 1.2+ (`false`). -/
  minTls13 : Bool := true
  deriving DecidableEq, Repr

/-- Connection and timeout configuration for `GrpcClient` and `HttpClient`. -/
structure ClientConfig where
  /-- Target host (IPv4/IPv6/hostname; ignored when `unixPath` is non-empty). -/
  host : String := "127.0.0.1"
  /-- Target TCP port. -/
  port : UInt16 := 80
  /-- Optional Unix domain socket path (`AF_UNIX`); overrides `host`/`port` when non-empty. -/
  unixPath : String := ""
  /-- Optional TLS 1.3 / mTLS configuration (`none` = plaintext `h2c` / HTTP/1.1). -/
  tls : Option ClientTlsConfig := none
  /-- TCP connect + TLS handshake timeout in milliseconds (default 5000). -/
  connectTimeoutMs : UInt32 := 5000
  /-- Per-operation I/O timeout in milliseconds (default 30000). -/
  ioTimeoutMs : UInt32 := 30000
  /-- Maximum message / response payload size in bytes (default 16 MiB). -/
  maxMessageBytes : UInt32 := 16 * 1024 * 1024
  deriving DecidableEq, Repr

/-- Construct a `ClientConfig` from a URL (`http://host:port`, `https://host:port`,
`unix://path`, `unixs://path`). -/
def ClientConfig.ofUrl (url : String) (tls : Option ClientTlsConfig := none) :
    Except String ClientConfig := do
  match ← parseEndpoint url with
  | .tcp host port useTls =>
    let tlsCfg := match tls with
      | some t => some t
      | none => if useTls then some {} else none
    return { host, port, unixPath := "", tls := tlsCfg }
  | .unix path useTls =>
    let tlsCfg := match tls with
      | some t => some t
      | none => if useTls then some {} else none
    return { host := "localhost", port := 0, unixPath := path, tls := tlsCfg }

private def unpackTls (tls : Option ClientTlsConfig) :
    UInt8 × String × String × String × String × UInt8 × UInt8 :=
  match tls with
  | none => (0, "", "", "", "", 0, 1)
  | some t =>
    (1, t.caFile, t.certFile, t.keyFile, t.serverName,
     if t.verifyPeer then 1 else 0,
     if t.minTls13 then 1 else 0)

private def splitHeaderPairs (headers : List (String × String)) : Array String × Array String :=
  headers.foldl (fun (ks, vs) (k, v) => (ks.push k, vs.push v)) (#[], #[])

/-! ## HTTP/2 gRPC Client (`GrpcClient` & `GrpcStream`) -/

/-- Persistent HTTP/2 (`nghttp2` + optional OpenSSL 3 TLS/mTLS) gRPC client connection. -/
structure GrpcClient where
  raw : RawClient
  ioTimeoutMs : UInt32

/-- Handle to an active gRPC HTTP/2 stream (unary, server-streaming, or bidi-streaming). -/
structure GrpcStream where
  client : GrpcClient
  streamId : Int32

/-- Event returned by `GrpcStream.recv`. -/
inductive GrpcStreamEvent where
  /-- Next complete gRPC message payload received from the server. -/
  | message (payload : ByteArray)
  /-- Stream closed by server with gRPC status code and percent-decoded message. -/
  | closed (status : GrpcStatus) (statusCode : UInt32) (message : String)
  /-- Timed out waiting for server data (stream remains open). -/
  | timeout
  deriving DecidableEq

/-- Complete response of a unary gRPC call (`GrpcClient.unary`). -/
structure GrpcUnaryResponse where
  status : GrpcStatus
  statusCode : UInt32
  message : String
  payload : ByteArray
  deriving DecidableEq

namespace GrpcClient

/-- Connect to a gRPC server (`h2c`, TLS 1.3 / mTLS ALPN `h2`, or `unix://`). -/
def connect (cfg : ClientConfig) : IO GrpcClient := do
  let (useTls, ca, cert, key, sni, verify, tls13) := unpackTls cfg.tls
  let raw ← RawClient.connect cfg.host cfg.port cfg.unixPath
    useTls ca cert key sni verify tls13
    cfg.connectTimeoutMs cfg.ioTimeoutMs cfg.maxMessageBytes
  return { raw, ioTimeoutMs := cfg.ioTimeoutMs }

/-- Close the gRPC client connection and release all streams, TLS, and socket resources
(idempotent / double-close safe). -/
def close (cli : GrpcClient) : IO Unit :=
  cli.raw.close

/-- Open a new gRPC stream for `methodPath` (e.g. `"/pkg.Service/Method"`) with optional
lowercased HTTP/2 metadata headers (e.g. `[("authorization", "Bearer ...")]`). -/
def openStream (cli : GrpcClient) (methodPath : String)
    (metadata : List (String × String) := []) : IO GrpcStream := do
  let (ks, vs) := splitHeaderPairs metadata
  let sidBits ← cli.raw.streamOpen methodPath ks vs
  return { client := cli, streamId := Int32.ofBitVec sidBits.toBitVec }

/-- Perform a synchronous unary gRPC RPC (`send` + `halfClose` + await reply + trailers). -/
def unary (cli : GrpcClient) (methodPath : String) (reqPayload : ByteArray)
    (metadata : List (String × String) := []) (timeoutMs : UInt32 := 0) :
    IO GrpcUnaryResponse := do
  let stream ← cli.openStream methodPath metadata
  stream.client.raw.streamSend stream.streamId.toUInt32 reqPayload
  stream.client.raw.streamHalfClose stream.streamId.toUInt32
  let to := if timeoutMs == 0 then cli.ioTimeoutMs else timeoutMs
  let mut replyPayload := ByteArray.empty
  let mut finalStatus : GrpcStatus := .unknown
  let mut finalCode : UInt32 := GrpcStatus.unknown.toCode
  let mut finalMsg : String := ""
  let mut finished := false
  while !finished do
    let kind ← cli.raw.streamRecv stream.streamId.toUInt32 to
    if kind == 1 then
      replyPayload ← cli.raw.evPayload
    else if kind == 2 then
      let code ← cli.raw.evGrpcStatus
      let rawMsg ← cli.raw.evGrpcMessage
      finalCode := code
      finalStatus := GrpcStatus.ofCodeD code
      finalMsg := percentDecodeMessage rawMsg
      finished := true
    else
      cli.raw.streamCancel stream.streamId.toUInt32
      finalCode := GrpcStatus.deadlineExceeded.toCode
      finalStatus := .deadlineExceeded
      finalMsg := "unary gRPC call timed out"
      finished := true
  return { status := finalStatus, statusCode := finalCode, message := finalMsg, payload := replyPayload }

end GrpcClient

namespace GrpcStream

/-- Send one framed gRPC request message on an open client/bidi stream. -/
def send (s : GrpcStream) (payload : ByteArray) : IO Unit :=
  s.client.raw.streamSend s.streamId.toUInt32 payload

/-- Half-close the client send side (`END_STREAM`) while keeping the server receive side open. -/
def halfClose (s : GrpcStream) : IO Unit :=
  s.client.raw.streamHalfClose s.streamId.toUInt32

/-- Cancel the stream via HTTP/2 `RST_STREAM (CANCEL)`. -/
def cancel (s : GrpcStream) : IO Unit :=
  s.client.raw.streamCancel s.streamId.toUInt32

/-- Wait up to `timeoutMs` for the next message or stream close on `s`. -/
def recv (s : GrpcStream) (timeoutMs : UInt32 := 0) : IO GrpcStreamEvent := do
  let to := if timeoutMs == 0 then s.client.ioTimeoutMs else timeoutMs
  let kind ← s.client.raw.streamRecv s.streamId.toUInt32 to
  if kind == 1 then
    return .message (← s.client.raw.evPayload)
  else if kind == 2 then
    let code ← s.client.raw.evGrpcStatus
    let rawMsg ← s.client.raw.evGrpcMessage
    return .closed (GrpcStatus.ofCodeD code) code (percentDecodeMessage rawMsg)
  else
    return .timeout

end GrpcStream

/-! ## Native HTTP/1.1 + TLS 1.3 / mTLS Client (`HttpClient`) -/

/-- Parsed response from an `HttpClient` request. -/
structure HttpClientResponse where
  status : Nat
  headers : List (String × String)
  body : ByteArray
  deriving DecidableEq

/-- Decode response body as UTF-8 (lossy fallback to empty string on invalid UTF-8). -/
def HttpClientResponse.bodyText (resp : HttpClientResponse) : String :=
  (String.fromUTF8? resp.body).getD ""

/-- Look up a response header by case-insensitive name. -/
def HttpClientResponse.header? (resp : HttpClientResponse) (name : String) : Option String :=
  let key := name.toLower
  (resp.headers.find? fun h => h.1 == key).map Prod.snd

private def parseHexNat (s : String) : Option Nat := do
  let cs := s.trimAscii.toString.toList
  if cs.isEmpty then none
  let mut acc : Nat := 0
  for c in cs do
    let d ←
      if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
      else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
      else none
    acc := acc * 16 + d
  return acc

private def findCrlfFrom (b : ByteArray) (pos : Nat) : Option Nat :=
  let rec go (i : Nat) : Option Nat :=
    if h : i + 2 ≤ b.size then
      if b[i]'(by omega) == 13 && b[i + 1]'(by omega) == 10 then some i
      else go (i + 1)
    else none
  termination_by b.size - i
  go pos

private def decodeChunkedLoop (raw : ByteArray) (fuel pos : Nat) (acc : ByteArray) :
    Except String ByteArray :=
  match fuel with
  | 0 => .error "truncated chunked HTTP body"
  | fuel' + 1 =>
    match findCrlfFrom raw pos with
    | none => .error "missing CRLF after chunk size"
    | some lineEnd =>
      match String.fromUTF8? (raw.extract pos lineEnd) with
      | none => .error "invalid UTF-8 in chunk size"
      | some sizeLine =>
        let hexPart := (sizeLine.splitOn ";").headD sizeLine
        match parseHexNat hexPart with
        | none => .error s!"invalid chunk size: {hexPart}"
        | some 0 => .ok acc
        | some sz =>
          let dataStart := lineEnd + 2
          let dataEnd := dataStart + sz
          if h : dataEnd + 2 ≤ raw.size then
            if raw[dataEnd]'(by omega) != 13 || raw[dataEnd + 1]'(by omega) != 10 then
              .error "missing CRLF after chunk payload"
            else
              decodeChunkedLoop raw fuel' (dataEnd + 2) (acc ++ raw.extract dataStart dataEnd)
          else .error "truncated chunked HTTP payload"

/-- Parse raw HTTP/1.1 wire response bytes (pure, total; supports `Content-Length` and `chunked`). -/
def parseHttp1Response (raw : ByteArray) : Except String HttpClientResponse := do
  let some hdrEnd := findHeaderEnd raw | throw "incomplete HTTP/1.1 response headers"
  let some hdrStr := String.fromUTF8? (raw.extract 0 hdrEnd)
    | throw "invalid UTF-8 in HTTP/1.1 response headers"
  let lines := hdrStr.splitOn "\r\n"
  let some statusLine := lines.head? | throw "empty HTTP/1.1 response"
  let parts := (statusLine.splitOn " ").filter (· ≠ "")
  let status ← match parts with
    | _ :: codeStr :: _ =>
      match codeStr.toNat? with
      | some c => pure c
      | none => throw s!"invalid HTTP status code: {codeStr}"
    | _ => throw s!"malformed HTTP status line: {statusLine}"
  let hdrs : List (String × String) := (lines.drop 1).filterMap fun line =>
    match line.splitOn ":" with
    | name :: rest =>
      let k := name.trimAscii.toString.toLower
      if k.isEmpty then none
      else some (k, (":".intercalate rest).trimAscii.toString)
    | [] => none
  let rawBody := raw.extract (hdrEnd + 4) raw.size
  let isChunked : Bool := match (hdrs.find? fun h => h.1 == "transfer-encoding").map Prod.snd with
    | some v => decide ((v.toLower.splitOn "chunked").length > 1)
    | none => false
  let body ← match isChunked with
    | true => decodeChunkedLoop rawBody (rawBody.size + 1) 0 ByteArray.empty
    | false => do
      let clValues := (hdrs.filter fun h => h.1 == "content-length").map Prod.snd
      match clValues with
      | [] => pure rawBody
      | first :: rest =>
        let some expectedCl := first.trimAscii.toString.toNat?
          | throw s!"invalid Content-Length header: {first}"
        for other in rest do
          let some otherCl := other.trimAscii.toString.toNat?
            | throw s!"invalid Content-Length header: {other}"
          if otherCl ≠ expectedCl then
            throw s!"conflicting Content-Length headers: {expectedCl} vs {otherCl}"
        if rawBody.size < expectedCl then
          throw s!"truncated HTTP/1.1 response body (got {rawBody.size} of {expectedCl} bytes)"
        if rawBody.size > expectedCl then
          throw s!"HTTP/1.1 response body exceeds Content-Length (got {rawBody.size}, expected {expectedCl})"
        pure rawBody
  return { status, headers := hdrs, body }

namespace HttpClient

/-- Perform a synchronous HTTP/1.1 request (plaintext, TLS 1.3 / mTLS, TCP or `unix://`). -/
def request (cfg : ClientConfig) (method path : String)
    (body : ByteArray := ByteArray.empty) (headers : List (String × String) := []) :
    IO HttpClientResponse := do
  let (useTls, ca, cert, key, sni, verify, tls13) := unpackTls cfg.tls
  let (ks, vs) := splitHeaderPairs headers
  let raw ← RawClient.http1Request cfg.host cfg.port cfg.unixPath
    useTls ca cert key sni verify tls13
    method path ks vs body cfg.ioTimeoutMs cfg.maxMessageBytes
  match parseHttp1Response raw with
  | .ok resp => return resp
  | .error e => throw (IO.userError s!"HttpClient: {e}")

/-- Convenience HTTP/1.1 `GET`. -/
def get (cfg : ClientConfig) (path : String) (headers : List (String × String) := []) :
    IO HttpClientResponse :=
  request cfg "GET" path ByteArray.empty headers

/-- Convenience HTTP/1.1 `POST` with raw bytes. -/
def post (cfg : ClientConfig) (path : String) (body : ByteArray)
    (contentType : String := "application/octet-stream")
    (headers : List (String × String) := []) : IO HttpClientResponse :=
  request cfg "POST" path body (("Content-Type", contentType) :: headers)

/-- Convenience HTTP/1.1 `POST` with JSON string payload. -/
def postJson (cfg : ClientConfig) (path : String) (jsonBody : String)
    (headers : List (String × String) := []) : IO HttpClientResponse :=
  request cfg "POST" path jsonBody.toUTF8 (("Content-Type", "application/json") :: headers)

end HttpClient

/-! ## Persistent Keep-Alive HTTP/1.1 + TLS 1.3 / mTLS Session (`HttpSession`) -/

/-- Persistent keep-alive HTTP/1.1 client handle reusing TCP and TLS 1.3 / mTLS connections
(and `SSL_CTX`) across sequential requests, with automatic single reconnect on stale keep-alive
sockets and 60-second idle eviction. -/
structure HttpSession where
  raw : RawHttpSession
  ioTimeoutMs : UInt32

namespace HttpSession

/-- Open a persistent keep-alive HTTP/1.1 session for `cfg`. Validates TLS credentials up front
and establishes the underlying TCP/TLS socket lazily on first request (reusing it thereafter). -/
def connect (cfg : ClientConfig) : IO HttpSession := do
  let (useTls, ca, cert, key, sni, verify, tls13) := unpackTls cfg.tls
  let raw ← RawHttpSession.create cfg.host cfg.port cfg.unixPath
    useTls ca cert key sni verify tls13
    cfg.connectTimeoutMs cfg.ioTimeoutMs cfg.maxMessageBytes
  return { raw, ioTimeoutMs := cfg.ioTimeoutMs }

/-- Close the persistent HTTP/1.1 session and release its socket and TLS context
(idempotent / double-close safe). -/
def close (s : HttpSession) : IO Unit :=
  s.raw.close

/-- Perform an HTTP/1.1 request over the persistent keep-alive session `s`.
Reuses the open socket when the server supports `Connection: keep-alive` and transparently
reconnects once if an idle keep-alive socket was closed by the peer before any response bytes arrived. -/
def request (s : HttpSession) (method path : String)
    (body : ByteArray := ByteArray.empty) (headers : List (String × String) := [])
    (timeoutMs : UInt32 := 0) : IO HttpClientResponse := do
  let (ks, vs) := splitHeaderPairs headers
  let to := if timeoutMs == 0 then s.ioTimeoutMs else timeoutMs
  let raw ← s.raw.request method path ks vs body to
  match parseHttp1Response raw with
  | .ok resp => return resp
  | .error e => throw (IO.userError s!"HttpSession: {e}")

/-- Convenience keep-alive HTTP/1.1 `GET`. -/
def get (s : HttpSession) (path : String) (headers : List (String × String) := [])
    (timeoutMs : UInt32 := 0) : IO HttpClientResponse :=
  s.request "GET" path ByteArray.empty headers timeoutMs

/-- Convenience keep-alive HTTP/1.1 `POST` with raw bytes. -/
def post (s : HttpSession) (path : String) (body : ByteArray)
    (contentType : String := "application/octet-stream")
    (headers : List (String × String) := []) (timeoutMs : UInt32 := 0) : IO HttpClientResponse :=
  s.request "POST" path body (("Content-Type", contentType) :: headers) timeoutMs

/-- Convenience keep-alive HTTP/1.1 `POST` with JSON string payload. -/
def postJson (s : HttpSession) (path : String) (jsonBody : String)
    (headers : List (String × String) := []) (timeoutMs : UInt32 := 0) : IO HttpClientResponse :=
  s.request "POST" path jsonBody.toUTF8 (("Content-Type", "application/json") :: headers) timeoutMs

end HttpSession

/-- Alias for `HttpSession.connect`. -/
def HttpClient.connect (cfg : ClientConfig) : IO HttpSession :=
  HttpSession.connect cfg

end NetCore
