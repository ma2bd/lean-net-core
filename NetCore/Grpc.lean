import NetCore.Wire

/-!
# Pure Layer 2 gRPC Protocol Framing, Status Codes & Event Model (`NetCore/Grpc.lean`)

Zero `IO`, zero `@[extern]`, zero `partial`, zero `Lean.*`.
Provides:
- Complete gRPC status codes `0..16` (`GrpcStatus`) with wire-code and HTTP status mappings.
- Bounded 5-byte gRPC length-prefixed framing (`[compressed:1][len:4 BE][payload]`):
  `encodeGrpcFrame`, `splitGrpcFrames`, and `GrpcFrameError`.
- Pure RFC 3986 / gRPC `grpc-message` percent-encoding and percent-decoding.
- Pure server event ADT (`EventKind`, `ServerEvent`) shared by `SansIoServer`,
  `PortableServer`, and `Server`.
-/

namespace NetCore.Grpc

open NetCore.Wire

/-! ## gRPC Status Codes (0..16) -/

/-- Standard gRPC canonical status codes (`0` through `16`). -/
inductive GrpcStatus where
  | ok                  -- 0
  | cancelled           -- 1
  | unknown             -- 2
  | invalidArgument     -- 3
  | deadlineExceeded    -- 4
  | notFound            -- 5
  | alreadyExists       -- 6
  | permissionDenied    -- 7
  | resourceExhausted   -- 8
  | failedPrecondition  -- 9
  | aborted             -- 10
  | outOfRange          -- 11
  | unimplemented       -- 12
  | internal            -- 13
  | unavailable         -- 14
  | dataLoss            -- 15
  | unauthenticated     -- 16
  deriving DecidableEq, Repr, Inhabited

/-- Encode `GrpcStatus` to its canonical `UInt32` code (`0..16`). -/
def GrpcStatus.toCode : GrpcStatus → UInt32
  | .ok                 => 0
  | .cancelled          => 1
  | .unknown            => 2
  | .invalidArgument    => 3
  | .deadlineExceeded   => 4
  | .notFound           => 5
  | .alreadyExists      => 6
  | .permissionDenied   => 7
  | .resourceExhausted  => 8
  | .failedPrecondition => 9
  | .aborted            => 10
  | .outOfRange         => 11
  | .unimplemented      => 12
  | .internal           => 13
  | .unavailable        => 14
  | .dataLoss           => 15
  | .unauthenticated    => 16

/-- Decode a canonical `UInt32` code (`0..16`) into `GrpcStatus`, returning `none` if out of range. -/
def GrpcStatus.ofCode? : UInt32 → Option GrpcStatus
  | 0  => some .ok
  | 1  => some .cancelled
  | 2  => some .unknown
  | 3  => some .invalidArgument
  | 4  => some .deadlineExceeded
  | 5  => some .notFound
  | 6  => some .alreadyExists
  | 7  => some .permissionDenied
  | 8  => some .resourceExhausted
  | 9  => some .failedPrecondition
  | 10 => some .aborted
  | 11 => some .outOfRange
  | 12 => some .unimplemented
  | 13 => some .internal
  | 14 => some .unavailable
  | 15 => some .dataLoss
  | 16 => some .unauthenticated
  | _  => none

/-- Decode a `UInt32` code into `GrpcStatus`, defaulting unknown codes to `.unknown`. -/
def GrpcStatus.ofCodeD (c : UInt32) : GrpcStatus :=
  (GrpcStatus.ofCode? c).getD .unknown

/-- Map `GrpcStatus` to the conventional HTTP/1.1 status code. -/
def GrpcStatus.toHttpStatus : GrpcStatus → UInt16
  | .ok                 => 200
  | .cancelled          => 499
  | .unknown            => 500
  | .invalidArgument    => 400
  | .deadlineExceeded   => 504
  | .notFound           => 404
  | .alreadyExists      => 409
  | .permissionDenied   => 403
  | .resourceExhausted  => 429
  | .failedPrecondition => 400
  | .aborted            => 409
  | .outOfRange         => 400
  | .unimplemented      => 501
  | .internal           => 500
  | .unavailable        => 503
  | .dataLoss           => 500
  | .unauthenticated    => 401

/-- Canonical uppercase name of a `GrpcStatus`. -/
def GrpcStatus.name : GrpcStatus → String
  | .ok                 => "OK"
  | .cancelled          => "CANCELLED"
  | .unknown            => "UNKNOWN"
  | .invalidArgument    => "INVALID_ARGUMENT"
  | .deadlineExceeded   => "DEADLINE_EXCEEDED"
  | .notFound           => "NOT_FOUND"
  | .alreadyExists      => "ALREADY_EXISTS"
  | .permissionDenied   => "PERMISSION_DENIED"
  | .resourceExhausted  => "RESOURCE_EXHAUSTED"
  | .failedPrecondition => "FAILED_PRECONDITION"
  | .aborted            => "ABORTED"
  | .outOfRange         => "OUT_OF_RANGE"
  | .unimplemented      => "UNIMPLEMENTED"
  | .internal           => "INTERNAL"
  | .unavailable        => "UNAVAILABLE"
  | .dataLoss           => "DATA_LOSS"
  | .unauthenticated    => "UNAUTHENTICATED"

instance : ToString GrpcStatus where
  toString s := s!"{s.name}({s.toCode})"

/-! ## gRPC 5-Byte Length-Prefixed Framing (`[compressed:1][len:4 BE][payload]`) -/

/-- Default maximum gRPC message payload size (16 MiB, matching `c/net_transport.c`). -/
def defaultMaxGrpcFrameBytes : Nat := 16 * 1024 * 1024

/-- Errors produced by the gRPC 5-byte frame decoder. -/
inductive GrpcFrameError where
  /-- Compressed flag byte was non-zero while compression is disabled. -/
  | compressedUnsupported (flag : UInt8)
  /-- Declared payload length `actual` exceeds `maxFrameBytes`. -/
  | frameTooLarge (actual maxFrameBytes : Nat)
  deriving DecidableEq, Repr

instance : ToString GrpcFrameError where
  toString
    | .compressedUnsupported f => s!"gRPC compressed frame (flag={f}) not supported"
    | .frameTooLarge actual maxB => s!"gRPC message length {actual} exceeds limit {maxB}"

/-- Encode a single gRPC message into `[compressed:1][len:4 BE][payload]`.
Returns `none` if `payload.size > maxFrameBytes` or `payload.size ≥ 2^32`. -/
def encodeGrpcFrame (payload : ByteArray) (compressed : Bool := false)
    (maxFrameBytes : Nat := defaultMaxGrpcFrameBytes) : Option ByteArray :=
  if payload.size ≤ maxFrameBytes && payload.size < UInt32.size then
    let flag : UInt8 := if compressed then 1 else 0
    let hdr := pushUInt32BE
      ((ByteArray.emptyWithCapacity (5 + payload.size)).push flag)
      payload.size.toUInt32
    some (hdr ++ payload)
  else none

/-- Split all complete gRPC 5-byte frames from `buf` starting at `pos`. -/
def splitGrpcFramesLoop (buf : ByteArray) (maxFrameBytes : Nat) (allowCompressed : Bool)
    (pos : Nat) (acc : Array ByteArray) :
    Except GrpcFrameError (Array ByteArray × ByteArray) :=
  if hHdr : pos + 5 ≤ buf.size then
    let comp := buf[pos]'(by omega)
    match getUInt32BE? buf (pos + 1) with
    | none => .ok (acc, buf.extract pos buf.size)
    | some len32 =>
      let len := len32.toNat
      if comp != 0 && !allowCompressed then
        .error (.compressedUnsupported comp)
      else if maxFrameBytes < len then
        .error (.frameTooLarge len maxFrameBytes)
      else if hEnd : pos + 5 + len ≤ buf.size then
        let nextPos := pos + 5 + len
        splitGrpcFramesLoop buf maxFrameBytes allowCompressed nextPos
          (acc.push (buf.extract (pos + 5) nextPos))
      else
        .ok (acc, buf.extract pos buf.size)
  else
    .ok (acc, buf.extract pos buf.size)
termination_by buf.size - pos
decreasing_by
  omega

/-- Split complete `[compressed:1][len:4 BE][payload]` gRPC frames from the front of `buf`,
enforcing `maxFrameBytes` and optional compression rejection (total, `O(n)`). -/
def splitGrpcFrames (buf : ByteArray)
    (maxFrameBytes : Nat := defaultMaxGrpcFrameBytes)
    (allowCompressed : Bool := false) :
    Except GrpcFrameError (Array ByteArray × ByteArray) :=
  splitGrpcFramesLoop buf maxFrameBytes allowCompressed 0 #[]

/-! ## gRPC Percent-Encoding (`grpc-message` Header) -/

private def hexChar (n : UInt8) : UInt8 :=
  if n < 10 then 48 + n else 55 + n

private def fromHexChar (b : UInt8) : Option UInt8 :=
  if 48 ≤ b && b ≤ 57 then some (b - 48)
  else if 65 ≤ b && b ≤ 70 then some (b - 55)
  else if 97 ≤ b && b ≤ 102 then some (b - 87)
  else none

private def percentEncodeLoop (bytes : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=
  if h : i < bytes.size then
    let ch := bytes[i]'h
    if 0x20 ≤ ch && ch ≤ 0x7E && ch != 0x25 then
      percentEncodeLoop bytes (i + 1) (out.push ch)
    else
      let out' := out |>.push 0x25
                      |>.push (hexChar ((ch >>> 4) &&& 0x0F))
                      |>.push (hexChar (ch &&& 0x0F))
      percentEncodeLoop bytes (i + 1) out'
  else out
termination_by bytes.size - i

/-- Percent-encode a UTF-8 `grpc-message` string per gRPC over HTTP/2 spec
(printable ASCII `0x20..0x7E` except `%` pass through verbatim). -/
def percentEncodeMessage (msg : String) : String :=
  let bytes := msg.toUTF8
  let encoded := percentEncodeLoop bytes 0 (ByteArray.emptyWithCapacity bytes.size)
  (String.fromUTF8? encoded).getD ""

private def percentDecodeLoop (bytes : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=
  if h : i < bytes.size then
    let ch := bytes[i]'h
    if ch == 0x25 then
      if h2 : i + 2 < bytes.size then
        match fromHexChar (bytes[i + 1]'(by omega)), fromHexChar (bytes[i + 2]'h2) with
        | some hi, some lo =>
          percentDecodeLoop bytes (i + 3) (out.push ((hi <<< 4) ||| lo))
        | _, _ => percentDecodeLoop bytes (i + 1) (out.push ch)
      else percentDecodeLoop bytes (i + 1) (out.push ch)
    else percentDecodeLoop bytes (i + 1) (out.push ch)
  else out
termination_by bytes.size - i

/-- Percent-decode a gRPC `grpc-message` header value back to UTF-8. -/
def percentDecodeMessage (raw : String) : String :=
  let bytes := raw.toUTF8
  let decoded := percentDecodeLoop bytes 0 (ByteArray.emptyWithCapacity bytes.size)
  (String.fromUTF8? decoded).getD raw

/-! ## Server Transport Event Model -/

/-- Low-level event kind byte returned by `poll` / `popEvent` (matches `c/net_transport.c`). -/
inductive EventKind where
  | none              -- 0
  | httpRequest       -- 1
  | grpcMessage       -- 2
  | grpcStreamClosed  -- 3
  | watchFdReady      -- 4
  | shutdown          -- 5
  deriving DecidableEq, Repr

/-- Convert raw C event kind byte (`0..5`) to `EventKind`. -/
def EventKind.ofUInt8 : UInt8 → EventKind
  | 1 => .httpRequest
  | 2 => .grpcMessage
  | 3 => .grpcStreamClosed
  | 4 => .watchFdReady
  | 5 => .shutdown
  | _ => .none

/-- Convert `EventKind` to its raw C event code (`0..5`). -/
def EventKind.toUInt8 : EventKind → UInt8
  | .none             => 0
  | .httpRequest      => 1
  | .grpcMessage      => 2
  | .grpcStreamClosed => 3
  | .watchFdReady     => 4
  | .shutdown         => 5

/-- Decoded high-level server event emitted by `SansIoServer` / `PortableServer`. -/
inductive ServerEvent where
  /-- Poll timed out with no transport event. -/
  | timeout
  /-- HTTP/1.1 or non-gRPC HTTP/2 request. `connId` may have bit 63 set for HTTP/2 responses. -/
  | httpRequest (connId : UInt64) (method path token peerCn : String) (body : ByteArray)
  /-- Complete 5-byte-unwrapped gRPC message on `streamId` (`(connId << 32) | h2StreamId`). -/
  | grpcMessage (streamId : UInt64) (methodPath token peerCn : String) (payload : ByteArray)
  /-- Client gRPC stream was closed or reset (`streamId`). -/
  | grpcStreamClosed (streamId : UInt64)
  /-- An external watched fd registered via `watchFd` became readable. -/
  | watchFdReady
  /-- Graceful shutdown requested via `SIGINT` or `SIGTERM`. -/
  | shutdown
  deriving DecidableEq

end NetCore.Grpc
