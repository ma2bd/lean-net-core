/-!
# Pure Layer 2 Wire Framing & HTTP/1.1 Helpers (`NetCore/Wire.lean`)

Zero `IO`, zero `@[extern]`, zero `partial`, zero `Lean.*`.
Provides:
- Bounds-safe big-endian and little-endian integer encoding/decoding on `ByteArray`.
- Generic 4-byte BE length-prefixed framing (`encodeFrame` / `splitFrames`).
- Sender-tagged 12-byte BE peer framing (`encodePeerFrame` / `splitPeerFrames`,
  matching `c/net_peer.c` and `lean-etcd`).
- Versioned 6-byte LE framing (`encodeVersionedFrame` / `splitVersionedFrames`,
  matching `linera-rt`).
- Pure HTTP/1.1 response formatting, header helpers, constant-time token comparison,
  and listen URL parsing (`http://`, `https://`, `unix://`, `unixs://`).
-/

namespace NetCore.Wire

/-! ## Constants -/

/-- Default maximum generic/versioned binary frame payload (16 MiB). -/
def defaultMaxFrameBytes : Nat := 16 * 1024 * 1024

/-- Default maximum sender-tagged peer frame payload (32 MiB, matching `c/net_peer.c`). -/
def defaultMaxPeerFrameBytes : Nat := 32 * 1024 * 1024

/-- Default versioned binary wire protocol version. -/
def defaultWireVersion : UInt16 := 1

/-! ## Bounds-Safe Endian Integer Codecs -/

/-- Append a 16-bit big-endian unsigned integer to `b`. -/
@[inline] def pushUInt16BE (b : ByteArray) (v : UInt16) : ByteArray :=
  b |>.push (v >>> 8).toUInt8
    |>.push v.toUInt8

/-- Append a 32-bit big-endian unsigned integer to `b`. -/
@[inline] def pushUInt32BE (b : ByteArray) (v : UInt32) : ByteArray :=
  b |>.push (v >>> 24).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push v.toUInt8

/-- Append a 64-bit big-endian unsigned integer to `b`. -/
@[inline] def pushUInt64BE (b : ByteArray) (v : UInt64) : ByteArray :=
  b |>.push (v >>> 56).toUInt8
    |>.push (v >>> 48).toUInt8
    |>.push (v >>> 40).toUInt8
    |>.push (v >>> 32).toUInt8
    |>.push (v >>> 24).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push v.toUInt8

/-- Append a 16-bit little-endian unsigned integer to `b`. -/
@[inline] def pushUInt16LE (b : ByteArray) (v : UInt16) : ByteArray :=
  b |>.push v.toUInt8
    |>.push (v >>> 8).toUInt8

/-- Append a 32-bit little-endian unsigned integer to `b`. -/
@[inline] def pushUInt32LE (b : ByteArray) (v : UInt32) : ByteArray :=
  b |>.push v.toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 24).toUInt8

/-- Append a 64-bit little-endian unsigned integer to `b`. -/
@[inline] def pushUInt64LE (b : ByteArray) (v : UInt64) : ByteArray :=
  b |>.push v.toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 24).toUInt8
    |>.push (v >>> 32).toUInt8
    |>.push (v >>> 40).toUInt8
    |>.push (v >>> 48).toUInt8
    |>.push (v >>> 56).toUInt8

/-- Read a 16-bit big-endian unsigned integer at `pos` (bounds-checked). -/
@[inline] def getUInt16BE? (b : ByteArray) (pos : Nat) : Option UInt16 :=
  if h : pos + 2 ≤ b.size then
    let b0 := b[pos]'(by omega)
    let b1 := b[pos + 1]'(by omega)
    some ((b0.toUInt16 <<< 8) ||| b1.toUInt16)
  else none

/-- Read a 32-bit big-endian unsigned integer at `pos` (bounds-checked). -/
@[inline] def getUInt32BE? (b : ByteArray) (pos : Nat) : Option UInt32 :=
  if h : pos + 4 ≤ b.size then
    let b0 := b[pos]'(by omega)
    let b1 := b[pos + 1]'(by omega)
    let b2 := b[pos + 2]'(by omega)
    let b3 := b[pos + 3]'(by omega)
    some ((b0.toUInt32 <<< 24) ||| (b1.toUInt32 <<< 16) |||
          (b2.toUInt32 <<< 8)  ||| b3.toUInt32)
  else none

/-- Read a 64-bit big-endian unsigned integer at `pos` (bounds-checked). -/
@[inline] def getUInt64BE? (b : ByteArray) (pos : Nat) : Option UInt64 :=
  if h : pos + 8 ≤ b.size then
    let b0 := b[pos]'(by omega)
    let b1 := b[pos + 1]'(by omega)
    let b2 := b[pos + 2]'(by omega)
    let b3 := b[pos + 3]'(by omega)
    let b4 := b[pos + 4]'(by omega)
    let b5 := b[pos + 5]'(by omega)
    let b6 := b[pos + 6]'(by omega)
    let b7 := b[pos + 7]'(by omega)
    some ((b0.toUInt64 <<< 56) ||| (b1.toUInt64 <<< 48) |||
          (b2.toUInt64 <<< 40) ||| (b3.toUInt64 <<< 32) |||
          (b4.toUInt64 <<< 24) ||| (b5.toUInt64 <<< 16) |||
          (b6.toUInt64 <<< 8)  ||| b7.toUInt64)
  else none

/-- Read a 16-bit little-endian unsigned integer at `pos` (bounds-checked). -/
@[inline] def getUInt16LE? (b : ByteArray) (pos : Nat) : Option UInt16 :=
  if h : pos + 2 ≤ b.size then
    let b0 := b[pos]'(by omega)
    let b1 := b[pos + 1]'(by omega)
    some (b0.toUInt16 ||| (b1.toUInt16 <<< 8))
  else none

/-- Read a 32-bit little-endian unsigned integer at `pos` (bounds-checked). -/
@[inline] def getUInt32LE? (b : ByteArray) (pos : Nat) : Option UInt32 :=
  if h : pos + 4 ≤ b.size then
    let b0 := b[pos]'(by omega)
    let b1 := b[pos + 1]'(by omega)
    let b2 := b[pos + 2]'(by omega)
    let b3 := b[pos + 3]'(by omega)
    some (b0.toUInt32 ||| (b1.toUInt32 <<< 8) |||
          (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24))
  else none

/-- Read a 64-bit little-endian unsigned integer at `pos` (bounds-checked). -/
@[inline] def getUInt64LE? (b : ByteArray) (pos : Nat) : Option UInt64 :=
  if h : pos + 8 ≤ b.size then
    let b0 := b[pos]'(by omega)
    let b1 := b[pos + 1]'(by omega)
    let b2 := b[pos + 2]'(by omega)
    let b3 := b[pos + 3]'(by omega)
    let b4 := b[pos + 4]'(by omega)
    let b5 := b[pos + 5]'(by omega)
    let b6 := b[pos + 6]'(by omega)
    let b7 := b[pos + 7]'(by omega)
    some (b0.toUInt64 ||| (b1.toUInt64 <<< 8) |||
          (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
          (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) |||
          (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56))
  else none

/-! ## Binary Framing Error Type -/

/-- Errors produced by bounded binary frame decoders. -/
inductive FrameError where
  /-- Declared payload length `actual` exceeds configured `maxFrameBytes`. -/
  | frameTooLarge (actual maxFrameBytes : Nat)
  /-- Declared wire protocol version `ver` lies outside `[minVer, maxVer]`. -/
  | unsupportedVersion (ver minVer maxVer : UInt16)
  deriving DecidableEq, Repr

instance : ToString FrameError where
  toString
    | .frameTooLarge actual maxB =>
      s!"frame size {actual} exceeds limit {maxB}"
    | .unsupportedVersion v lo hi =>
      s!"unsupported wire protocol version {v} (supported: {lo}..{hi})"

/-! ## Generic 4-Byte BE Length-Prefixed Framing (`[len:4 BE][payload]`) -/

/-- Encode a generic binary frame `[len:4 BE][payload]`.
Returns `none` if `payload.size > maxFrameBytes` or `payload.size ≥ 2^32`. -/
def encodeFrame (payload : ByteArray) (maxFrameBytes : Nat := defaultMaxFrameBytes) :
    Option ByteArray :=
  if payload.size ≤ maxFrameBytes && payload.size < UInt32.size then
    let hdr := pushUInt32BE (ByteArray.emptyWithCapacity (4 + payload.size)) payload.size.toUInt32
    some (hdr ++ payload)
  else none

/-- Decode a single 4-byte BE frame starting at offset `pos`. -/
def decodeOneFrameAt (buf : ByteArray) (pos maxFrameBytes : Nat) :
    Except FrameError (Option (ByteArray × Nat)) :=
  match getUInt32BE? buf pos with
  | none => .ok none
  | some len32 =>
    let len := len32.toNat
    if maxFrameBytes < len then
      .error (.frameTooLarge len maxFrameBytes)
    else if pos + 4 + len ≤ buf.size then
      .ok (some (buf.extract (pos + 4) (pos + 4 + len), pos + 4 + len))
    else
      .ok none

/-- Split all complete 4-byte BE frames from `buf` starting at `pos`. -/
def splitFramesLoop (buf : ByteArray) (maxFrameBytes : Nat) (pos : Nat)
    (acc : Array ByteArray) : Except FrameError (Array ByteArray × ByteArray) :=
  match getUInt32BE? buf pos with
  | none => .ok (acc, buf.extract pos buf.size)
  | some len32 =>
    let len := len32.toNat
    if maxFrameBytes < len then
      .error (.frameTooLarge len maxFrameBytes)
    else if hEnd : pos + 4 + len ≤ buf.size then
      let nextPos := pos + 4 + len
      splitFramesLoop buf maxFrameBytes nextPos
        (acc.push (buf.extract (pos + 4) nextPos))
    else
      .ok (acc, buf.extract pos buf.size)
termination_by buf.size - pos
decreasing_by
  omega

/-- Split complete `[len:4 BE][payload]` frames from the front of `buf`, enforcing
`maxFrameBytes` (total, `O(n)`). Returns `(frames, trailingIncompleteBytes)`. -/
def splitFrames (buf : ByteArray) (maxFrameBytes : Nat := defaultMaxFrameBytes) :
    Except FrameError (Array ByteArray × ByteArray) :=
  splitFramesLoop buf maxFrameBytes 0 #[]

/-! ## Sender-Tagged 12-Byte BE Peer Framing (`[fromId:8 BE][len:4 BE][payload]`) -/

/-- A decoded sender-tagged peer frame (matching `c/net_peer.c` wire layout). -/
structure PeerFrame where
  fromId : UInt64
  payload : ByteArray
  deriving DecidableEq

/-- Encode a sender-tagged peer frame `[fromId:8 BE][len:4 BE][payload]`.
Returns `none` if `payload.size > maxFrameBytes` or `payload.size ≥ 2^32`. -/
def encodePeerFrame (fromId : UInt64) (payload : ByteArray)
    (maxFrameBytes : Nat := defaultMaxPeerFrameBytes) : Option ByteArray :=
  if payload.size ≤ maxFrameBytes && payload.size < UInt32.size then
    let hdr := pushUInt32BE
      (pushUInt64BE (ByteArray.emptyWithCapacity (12 + payload.size)) fromId)
      payload.size.toUInt32
    some (hdr ++ payload)
  else none

/-- Split all complete 12-byte BE sender-tagged peer frames from `buf` starting at `pos`. -/
def splitPeerFramesLoop (buf : ByteArray) (maxFrameBytes : Nat) (pos : Nat)
    (acc : Array PeerFrame) : Except FrameError (Array PeerFrame × ByteArray) :=
  match getUInt64BE? buf pos, getUInt32BE? buf (pos + 8) with
  | some fromId, some len32 =>
    let len := len32.toNat
    if maxFrameBytes < len then
      .error (.frameTooLarge len maxFrameBytes)
    else if hEnd : pos + 12 + len ≤ buf.size then
      let nextPos := pos + 12 + len
      let frame : PeerFrame := { fromId, payload := buf.extract (pos + 12) nextPos }
      splitPeerFramesLoop buf maxFrameBytes nextPos (acc.push frame)
    else
      .ok (acc, buf.extract pos buf.size)
  | _, _ => .ok (acc, buf.extract pos buf.size)
termination_by buf.size - pos
decreasing_by
  omega

/-- Split complete `[fromId:8 BE][len:4 BE][payload]` peer frames from `buf`,
enforcing `maxFrameBytes` (total, `O(n)`). -/
def splitPeerFrames (buf : ByteArray) (maxFrameBytes : Nat := defaultMaxPeerFrameBytes) :
    Except FrameError (Array PeerFrame × ByteArray) :=
  splitPeerFramesLoop buf maxFrameBytes 0 #[]

/-! ## Versioned 6-Byte LE Framing (`[len:4 LE][ver:2 LE][payload]`) -/

/-- A decoded versioned wire frame (matching `linera-rt` `Tcp.lean` wire layout). -/
structure VersionedFrame where
  version : UInt16
  payload : ByteArray
  deriving DecidableEq

/-- Encode a versioned wire frame `[len:4 LE][ver:2 LE][payload]`.
Returns `none` if `payload.size > maxFrameBytes` or `payload.size ≥ 2^32`. -/
def encodeVersionedFrame (version : UInt16) (payload : ByteArray)
    (maxFrameBytes : Nat := defaultMaxFrameBytes) : Option ByteArray :=
  if payload.size ≤ maxFrameBytes && payload.size < UInt32.size then
    let hdr := pushUInt16LE
      (pushUInt32LE (ByteArray.emptyWithCapacity (6 + payload.size)) payload.size.toUInt32)
      version
    some (hdr ++ payload)
  else none

/-- Split all complete 6-byte LE versioned frames from `buf` starting at `pos`. -/
def splitVersionedFramesLoop (buf : ByteArray) (maxFrameBytes : Nat)
    (minVersion maxVersion : UInt16) (pos : Nat) (acc : Array VersionedFrame) :
    Except FrameError (Array VersionedFrame × ByteArray) :=
  match getUInt32LE? buf pos, getUInt16LE? buf (pos + 4) with
  | some len32, some ver =>
    let len := len32.toNat
    if ver < minVersion || maxVersion < ver then
      .error (.unsupportedVersion ver minVersion maxVersion)
    else if maxFrameBytes < len then
      .error (.frameTooLarge len maxFrameBytes)
    else if hEnd : pos + 6 + len ≤ buf.size then
      let nextPos := pos + 6 + len
      let frame : VersionedFrame := { version := ver, payload := buf.extract (pos + 6) nextPos }
      splitVersionedFramesLoop buf maxFrameBytes minVersion maxVersion nextPos (acc.push frame)
    else
      .ok (acc, buf.extract pos buf.size)
  | _, _ => .ok (acc, buf.extract pos buf.size)
termination_by buf.size - pos
decreasing_by
  omega

/-- Split complete `[len:4 LE][ver:2 LE][payload]` frames from `buf`, enforcing
`maxFrameBytes` and `[minVersion, maxVersion]` (total, `O(n)`). -/
def splitVersionedFrames (buf : ByteArray)
    (maxFrameBytes : Nat := defaultMaxFrameBytes)
    (minVersion : UInt16 := defaultWireVersion)
    (maxVersion : UInt16 := defaultWireVersion) :
    Except FrameError (Array VersionedFrame × ByteArray) :=
  splitVersionedFramesLoop buf maxFrameBytes minVersion maxVersion 0 #[]

/-! ## Incremental Chunk Stream Feeding Helpers -/

/-- Concatenate an array/list of byte chunks in order. -/
def concatChunks (chunks : List ByteArray) : ByteArray :=
  chunks.foldl (· ++ ·) ByteArray.empty

/-- Feed arbitrary TCP chunks incrementally into a pure frame splitter `split`. -/
def feedChunks {α ε : Type}
    (split : ByteArray → Except ε (Array α × ByteArray))
    (chunks : List ByteArray) : Except ε (Array α × ByteArray) :=
  let rec go : List ByteArray → Array α → ByteArray → Except ε (Array α × ByteArray)
    | [], acc, rem => .ok (acc, rem)
    | c :: cs, acc, rem =>
      match split (rem ++ c) with
      | .error e => .error e
      | .ok (frames, rem') => go cs (acc ++ frames) rem'
  go chunks #[] ByteArray.empty

/-! ## Pure HTTP/1.1 Formatting & Auth Helpers -/

/-- Standard HTTP reason phrase for common status codes. -/
def httpStatusReason : Nat → String
  | 200 => "OK"
  | 201 => "Created"
  | 202 => "Accepted"
  | 204 => "No Content"
  | 400 => "Bad Request"
  | 401 => "Unauthorized"
  | 403 => "Forbidden"
  | 404 => "Not Found"
  | 405 => "Method Not Allowed"
  | 409 => "Conflict"
  | 413 => "Payload Too Large"
  | 429 => "Too Many Requests"
  | 431 => "Request Header Fields Too Large"
  | 500 => "Internal Server Error"
  | 502 => "Bad Gateway"
  | 503 => "Service Unavailable"
  | 504 => "Gateway Timeout"
  | _ => "OK"

/-- Structured HTTP/1.1 response ready to serialize with `formatHttp1Response`. -/
structure HttpResponse where
  status : Nat := 200
  reason : String := "OK"
  contentType : String := "application/json"
  body : ByteArray := ByteArray.empty
  extraHeaders : List (String × String) := []
  keepAlive : Bool := false
  deriving DecidableEq

/-- Convenience JSON response constructor. -/
def HttpResponse.json (status : Nat) (body : String) (reason : String := httpStatusReason status) :
    HttpResponse :=
  { status, reason, contentType := "application/json", body := body.toUTF8 }

/-- Convenience plain-text response constructor. -/
def HttpResponse.text (status : Nat) (body : String)
    (contentType : String := "text/plain; charset=utf-8")
    (reason : String := httpStatusReason status) : HttpResponse :=
  { status, reason, contentType, body := body.toUTF8 }

/-- Serialize an `HttpResponse` into HTTP/1.1 wire bytes (also parsed cleanly by
`c/net_transport.c` when replying on an HTTP/2 non-gRPC stream). -/
def formatHttp1Response (resp : HttpResponse) : ByteArray :=
  let extra := resp.extraHeaders.foldl (fun acc (k, v) => acc ++ s!"{k}: {v}\r\n") ""
  let connHdr := if resp.keepAlive then "Connection: keep-alive\r\n" else "Connection: close\r\n"
  let hdr :=
    s!"HTTP/1.1 {resp.status} {resp.reason}\r\n"
      ++ s!"Content-Type: {resp.contentType}\r\n"
      ++ s!"Content-Length: {resp.body.size}\r\n"
      ++ extra
      ++ connHdr
      ++ "\r\n"
  hdr.toUTF8 ++ resp.body

/-- Find the byte offset of `\r\n\r\n` inside `b`, if present. -/
def findHeaderEnd (b : ByteArray) : Option Nat :=
  let rec go (i : Nat) : Option Nat :=
    if h : i + 4 ≤ b.size then
      if b[i]'(by omega) == 13 && b[i + 1]'(by omega) == 10 &&
         b[i + 2]'(by omega) == 13 && b[i + 3]'(by omega) == 10 then
        some i
      else go (i + 1)
    else none
  termination_by b.size - i
  go 0

/-- Constant-time byte-by-byte string comparison (no early exit on mismatch). -/
def constTimeEq (a b : String) : Bool :=
  let ba := a.toUTF8
  let bb := b.toUTF8
  if h : ba.size = bb.size then
    let rec go (i : Nat) (diff : UInt8) : UInt8 :=
      if hi : i < ba.size then
        let x := ba[i]'hi
        let y := bb[i]'(h ▸ hi)
        go (i + 1) (diff ||| (x ^^^ y))
      else diff
    termination_by ba.size - i
    go 0 0 == 0
  else false

/-- Strip an optional case-insensitive `"Bearer "` prefix from an Authorization value. -/
def stripBearerPrefix (s : String) : String :=
  let trimmed := s.trimAscii.toString
  if trimmed.length ≥ 7 && (trimmed.take 7).toString.toLower == "bearer " then
    (trimmed.drop 7).toString.trimAscii.toString
  else trimmed

/-! ## Listen / Connect URL Parsing -/

/-- Parsed network bind or dial target. -/
inductive Endpoint where
  | tcp (host : String) (port : UInt16) (useTls : Bool)
  | unix (path : String) (useTls : Bool)
  deriving DecidableEq, Repr

/-- Parse a URL (`http://host:port`, `https://host:port`, `http://[::1]:port`,
`unix:///path`, `unixs:///path`, or bare `host:port` / `[::1]:port`) into an `Endpoint`.
IPv6 hosts are returned unbracketed (e.g. `"::1"`). Accepts `port = 0` for ephemeral OS assignment. -/
def parseEndpoint (url : String) : Except String Endpoint := do
  let u := url.trimAscii.toString
  if u.startsWith "unix://" then
    let p := (u.drop 7).toString
    if p.isEmpty then throw s!"empty unix socket path: {url}"
    return .unix p false
  else if u.startsWith "unixs://" then
    let p := (u.drop 8).toString
    if p.isEmpty then throw s!"empty unixs socket path: {url}"
    return .unix p true
  else
    let (useTls, stripped) :=
      if u.startsWith "https://" then (true, (u.drop 8).toString)
      else if u.startsWith "http://" then (false, (u.drop 7).toString)
      else (false, u)
    let hostPort := (stripped.splitOn "/").headD stripped
    if hostPort.startsWith "[" then
      match hostPort.splitOn "]" with
      | [bracketHost, rest] =>
        let host := (bracketHost.drop 1).toString
        if host.isEmpty then throw s!"empty IPv6 host in endpoint: {url}"
        if !rest.startsWith ":" then
          throw s!"missing port after IPv6 host in endpoint: {url}"
        let portStr := (rest.drop 1).toString
        let some p := portStr.toNat? | throw s!"invalid port in endpoint: {url}"
        if p ≥ 65536 then throw s!"port out of range (expected 0..65535): {p}"
        return .tcp host p.toUInt16 useTls
      | _ => throw s!"invalid bracketed IPv6 endpoint: {url}"
    else
      match hostPort.splitOn ":" with
      | [host, portStr] =>
        if host.isEmpty then throw s!"empty host in endpoint: {url}"
        let some p := portStr.toNat? | throw s!"invalid port in endpoint: {url}"
        if p ≥ 65536 then throw s!"port out of range (expected 0..65535): {p}"
        let normHost := if host == "localhost" then "127.0.0.1" else host
        return .tcp normHost p.toUInt16 useTls
      | _ => throw s!"invalid endpoint (expected [http|https]://host:port, [ipv6]:port, or unix://path): {url}"

end NetCore.Wire
