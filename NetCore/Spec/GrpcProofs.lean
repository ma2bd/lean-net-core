import NetCore.Grpc
import NetCore.Spec.Bytes

/-!
# Formal Proofs for gRPC Framing & Status Codes (`NetCore/Spec/GrpcProofs.lean`)

Zero `IO`, zero FFI, zero Mathlib, zero `sorry`, strictly `{propext, Classical.choice, Quot.sound}`.

Proves:
1. Canonical gRPC status code bijection (`0..16`): `ofCode?_toCode`, `toCode_lt_17`, `toCode_injective`.
2. gRPC 5-byte frame encoding/decoding single-frame and multi-frame round-trips.
3. Arbitrary TCP chunk-split equivalence: incremental `feedChunks` over ANY list of chunks
   (including 1-byte fragmentation) produces the exact same result (frames, remainder, or error)
   as one-shot `splitGrpcFrames` on `concatChunks chunks`.
4. Bounds and compression enforcement:
   - Oversized encode returns `none`.
   - Oversized header is rejected with `.error (.frameTooLarge ...)`.
   - Compressed flag (when disabled) is rejected with `.error (.compressedUnsupported ...)`.
   - Every decoded frame has `frame.size ≤ maxFrameBytes`.
-/

namespace NetCore.Spec.Grpc

open NetCore.Wire NetCore.Grpc NetCore.Spec

/-! ## 1. gRPC Status Codes (0..16) -/

theorem GrpcStatus.ofCode?_toCode (s : GrpcStatus) :
    GrpcStatus.ofCode? s.toCode = some s := by
  cases s <;> rfl

theorem GrpcStatus.toCode_lt_17 (s : GrpcStatus) : s.toCode.toNat < 17 := by
  cases s <;> decide

theorem GrpcStatus.toCode_injective {a b : GrpcStatus} (h : a.toCode = b.toCode) : a = b := by
  have h1 := GrpcStatus.ofCode?_toCode a
  have h2 := GrpcStatus.ofCode?_toCode b
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

theorem GrpcStatus.ofCode?_none_of_ge_17 (c : UInt32) (h : 17 ≤ c.toNat) :
    GrpcStatus.ofCode? c = none := by
  unfold GrpcStatus.ofCode?
  have hne : ∀ (k : UInt32), k.toNat < 17 → c ≠ k := fun k hk heq => by
    subst heq; omega
  have h0 : c ≠ 0 := hne 0 (by decide)
  have h1 : c ≠ 1 := hne 1 (by decide)
  have h2 : c ≠ 2 := hne 2 (by decide)
  have h3 : c ≠ 3 := hne 3 (by decide)
  have h4 : c ≠ 4 := hne 4 (by decide)
  have h5 : c ≠ 5 := hne 5 (by decide)
  have h6 : c ≠ 6 := hne 6 (by decide)
  have h7 : c ≠ 7 := hne 7 (by decide)
  have h8 : c ≠ 8 := hne 8 (by decide)
  have h9 : c ≠ 9 := hne 9 (by decide)
  have h10 : c ≠ 10 := hne 10 (by decide)
  have h11 : c ≠ 11 := hne 11 (by decide)
  have h12 : c ≠ 12 := hne 12 (by decide)
  have h13 : c ≠ 13 := hne 13 (by decide)
  have h14 : c ≠ 14 := hne 14 (by decide)
  have h15 : c ≠ 15 := hne 15 (by decide)
  have h16 : c ≠ 16 := hne 16 (by decide)
  split <;> first | rfl | contradiction

/-! ## 2. `splitGrpcFramesLoop` Structural Lemmas -/

private theorem splitGrpcFramesLoop_acc (buf : ByteArray) (maxB : Nat) (allowComp : Bool)
    (pos : Nat) (acc : Array ByteArray) :
    splitGrpcFramesLoop buf maxB allowComp pos acc =
      match splitGrpcFramesLoop buf maxB allowComp pos #[] with
      | .error e => .error e
      | .ok (fs, rem) => .ok (acc ++ fs, rem) := by
  rw [splitGrpcFramesLoop.eq_def (acc := acc), splitGrpcFramesLoop.eq_def (acc := #[])]
  by_cases hHdr : pos + 5 ≤ buf.size
  · simp only [hHdr, ↓reduceDIte]
    cases hSome : getUInt32BE? buf (pos + 1) with
    | none => simp
    | some len32 =>
      simp only []
      by_cases hComp : (buf[pos]'(by omega) != 0 && !allowComp) = true
      · simp [hComp]
      · simp only [hComp, Bool.false_eq_true, ↓reduceIte]
        by_cases hBig : maxB < len32.toNat
        · simp [hBig]
        · simp only [hBig, ↓reduceIte]
          by_cases hEnd : pos + 5 + len32.toNat ≤ buf.size
          · simp only [hEnd, ↓reduceDIte]
            have ih1 := splitGrpcFramesLoop_acc buf maxB allowComp (pos + 5 + len32.toNat)
              (acc.push (buf.extract (pos + 5) (pos + 5 + len32.toNat)))
            have ih2 := splitGrpcFramesLoop_acc buf maxB allowComp (pos + 5 + len32.toNat)
              ((#[]).push (buf.extract (pos + 5) (pos + 5 + len32.toNat)))
            rw [ih1, ih2]
            cases splitGrpcFramesLoop buf maxB allowComp (pos + 5 + len32.toNat) #[] with
            | error e => rfl
            | ok pair =>
              simp only [Array.push_eq_append, Array.append_assoc, Array.empty_append]
          · simp [hEnd]
  · simp [hHdr]
termination_by buf.size - pos
decreasing_by
  all_goals omega

theorem splitGrpcFrames_empty (maxB : Nat) (allowComp : Bool) :
    splitGrpcFrames ByteArray.empty maxB allowComp = .ok (#[], ByteArray.empty) := by
  unfold splitGrpcFrames
  rw [splitGrpcFramesLoop.eq_def]
  simp

/-- Shift lemma: running `splitGrpcFramesLoop` at `pos` equals running `splitGrpcFrames`
on the extracted suffix `buf.extract pos buf.size`. -/
theorem splitGrpcFramesLoop_eq_split_extract (buf : ByteArray) (maxB : Nat) (allowComp : Bool)
    (pos : Nat) (hpos : pos ≤ buf.size) :
    splitGrpcFramesLoop buf maxB allowComp pos #[] =
      splitGrpcFrames (buf.extract pos buf.size) maxB allowComp := by
  unfold splitGrpcFrames
  rw [splitGrpcFramesLoop.eq_def (pos := pos), splitGrpcFramesLoop.eq_def (pos := 0)]
  by_cases hHdr : pos + 5 ≤ buf.size
  · have hHdr' : 0 + 5 ≤ (buf.extract pos buf.size).size := by simp; omega
    simp only [hHdr, hHdr', ↓reduceDIte]
    have hcomp' : (buf.extract pos buf.size)[0]'(by omega) = buf[pos]'(by omega) := by
      simp [ByteArray.getElem_extract]
    have hget' : getUInt32BE? (buf.extract pos buf.size) (0 + 1) = getUInt32BE? buf (pos + 1) := by
      rw [getUInt32BE?_extract_shift]
    rw [hcomp', hget']
    cases hSome : getUInt32BE? buf (pos + 1) with
    | none =>
      simp only [ByteArray.extract_full]
    | some len32 =>
      simp only []
      by_cases hComp : (buf[pos]'(by omega) != 0 && !allowComp) = true
      · simp [hComp]
      · simp only [hComp, Bool.false_eq_true, ↓reduceIte]
        by_cases hBig : maxB < len32.toNat
        · simp [hBig]
        · simp only [hBig, ↓reduceIte]
          by_cases hEnd : pos + 5 + len32.toNat ≤ buf.size
          · have hEnd' : 0 + 5 + len32.toNat ≤ (buf.extract pos buf.size).size := by simp; omega
            simp only [hEnd, hEnd', ↓reduceDIte]
            have hpl : (buf.extract pos buf.size).extract (0 + 5) (0 + 5 + len32.toNat) =
                buf.extract (pos + 5) (pos + 5 + len32.toNat) := by
              rw [ByteArray.extract_extract_shift buf pos 5 (5 + len32.toNat) (by omega)]
              simp only [Nat.add_assoc]
            rw [hpl]
            rw [splitGrpcFramesLoop_acc (buf := buf),
                splitGrpcFramesLoop_acc (buf := buf.extract pos buf.size)]
            have ih1 := splitGrpcFramesLoop_eq_split_extract buf maxB allowComp
              (pos + 5 + len32.toNat) hEnd
            have ih2 := splitGrpcFramesLoop_eq_split_extract (buf.extract pos buf.size) maxB allowComp
              (0 + 5 + len32.toNat) hEnd'
            unfold splitGrpcFrames at ih1 ih2
            have htail : (buf.extract pos buf.size).extract (0 + 5 + len32.toNat)
                (buf.extract pos buf.size).size = buf.extract (pos + 5 + len32.toNat) buf.size := by
              apply ByteArray.ext_iff.mpr
              refine ⟨by simp; omega, fun i hi1 hi2 => ?_⟩
              rw [ByteArray.getElem_extract, ByteArray.getElem_extract, ByteArray.getElem_extract]
              congr 1; omega
            rw [ih1, ih2, htail]
          · have hEnd' : ¬ (0 + 5 + len32.toNat ≤ (buf.extract pos buf.size).size) := by simp; omega
            simp only [hEnd, hEnd', ↓reduceDIte, ByteArray.extract_full]
  · have hHdr' : ¬ (0 + 5 ≤ (buf.extract pos buf.size).size) := by simp; omega
    simp only [hHdr, hHdr', ↓reduceDIte, ByteArray.extract_full]
termination_by buf.size - pos
decreasing_by
  all_goals (try simp); omega

private theorem splitGrpcFramesLoop_rem_idempotent (buf : ByteArray) (maxB : Nat) (allowComp : Bool)
    (pos : Nat) (acc fs : Array ByteArray) (rem : ByteArray)
    (hpos : pos ≤ buf.size)
    (hloop : splitGrpcFramesLoop buf maxB allowComp pos acc = .ok (fs, rem)) :
    splitGrpcFrames rem maxB allowComp = .ok (#[], rem) := by
  rw [splitGrpcFramesLoop.eq_def] at hloop
  by_cases hHdr : pos + 5 ≤ buf.size
  · simp only [hHdr, ↓reduceDIte] at hloop
    cases hSome : getUInt32BE? buf (pos + 1) with
    | none =>
      exfalso
      unfold getUInt32BE? at hSome
      have h4 : pos + 1 + 4 ≤ buf.size := by omega
      simp only [h4, ↓reduceDIte] at hSome
      cases hSome
    | some len32 =>
      rw [hSome] at hloop
      simp only [] at hloop
      by_cases hComp : (buf[pos]'(by omega) != 0 && !allowComp) = true
      · simp [hComp] at hloop
      · simp only [hComp, Bool.false_eq_true, ↓reduceIte] at hloop
        by_cases hBig : maxB < len32.toNat
        · simp [hBig] at hloop
        · simp only [hBig, ↓reduceIte] at hloop
          by_cases hEnd : pos + 5 + len32.toNat ≤ buf.size
          · simp only [hEnd, ↓reduceDIte] at hloop
            exact splitGrpcFramesLoop_rem_idempotent buf maxB allowComp
              (pos + 5 + len32.toNat) (acc.push (buf.extract (pos + 5) (pos + 5 + len32.toNat)))
              fs rem hEnd hloop
          · simp only [hEnd, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hloop
            rcases hloop with ⟨_, rfl⟩
            unfold splitGrpcFrames
            rw [splitGrpcFramesLoop.eq_def]
            have hHdr' : 0 + 5 ≤ (buf.extract pos buf.size).size := by simp; omega
            have hcomp' : (buf.extract pos buf.size)[0]'(by omega) = buf[pos]'(by omega) := by
              simp [ByteArray.getElem_extract]
            have hget' : getUInt32BE? (buf.extract pos buf.size) (0 + 1) = some len32 := by
              rw [getUInt32BE?_extract_shift]; exact hSome
            have hEnd' : ¬ (0 + 5 + len32.toNat ≤ (buf.extract pos buf.size).size) := by simp; omega
            simp only [hHdr', ↓reduceDIte, hcomp', hget', hComp, Bool.false_eq_true, ↓reduceIte,
                       hBig, hEnd', ByteArray.extract_full]
  · simp only [hHdr, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hloop
    rcases hloop with ⟨_, rfl⟩
    unfold splitGrpcFrames
    rw [splitGrpcFramesLoop.eq_def]
    have hHdr' : ¬ (0 + 5 ≤ (buf.extract pos buf.size).size) := by simp; omega
    simp only [hHdr', ↓reduceDIte, ByteArray.extract_full]
termination_by buf.size - pos
decreasing_by
  omega

/-- Remainder returned by `splitGrpcFrames` contains no further complete frames or errors. -/
theorem splitGrpcFrames_rem_idempotent (buf : ByteArray) (maxB : Nat) (allowComp : Bool)
    (fs : Array ByteArray) (rem : ByteArray)
    (h : splitGrpcFrames buf maxB allowComp = .ok (fs, rem)) :
    splitGrpcFrames rem maxB allowComp = .ok (#[], rem) :=
  splitGrpcFramesLoop_rem_idempotent buf maxB allowComp 0 #[] fs rem (Nat.zero_le _) h

private theorem splitGrpcFramesLoop_append (a b : ByteArray) (maxB : Nat) (allowComp : Bool)
    (pos : Nat) (hpos : pos ≤ a.size) :
    splitGrpcFramesLoop (a ++ b) maxB allowComp pos #[] =
      match splitGrpcFramesLoop a maxB allowComp pos #[] with
      | .error e => .error e
      | .ok (xs, rem) =>
        match splitGrpcFrames (rem ++ b) maxB allowComp with
        | .error e => .error e
        | .ok (ys, rem') => .ok (xs ++ ys, rem') := by
  by_cases hHdr : pos + 5 ≤ a.size
  · have hHdr' : pos + 5 ≤ (a ++ b).size := by simp; omega
    have hcomp' : (a ++ b)[pos]'(by omega) = a[pos]'(by omega) :=
      ByteArray.getElem_append_left (by omega)
    have hget' : getUInt32BE? (a ++ b) (pos + 1) = getUInt32BE? a (pos + 1) :=
      getUInt32BE?_append_left (by omega)
    cases hSome : getUInt32BE? a (pos + 1) with
    | none =>
      exfalso; unfold getUInt32BE? at hSome
      have h4 : pos + 1 + 4 ≤ a.size := by omega
      simp only [h4, ↓reduceDIte] at hSome
      cases hSome
    | some len32 =>
      by_cases hComp : (a[pos]'(by omega) != 0 && !allowComp) = true
      · rw [splitGrpcFramesLoop.eq_def (buf := a ++ b), splitGrpcFramesLoop.eq_def (buf := a)]
        simp only [hHdr, hHdr', ↓reduceDIte, hcomp', hget', hSome, hComp, ↓reduceIte]
      · by_cases hBig : maxB < len32.toNat
        · rw [splitGrpcFramesLoop.eq_def (buf := a ++ b), splitGrpcFramesLoop.eq_def (buf := a)]
          simp only [hHdr, hHdr', ↓reduceDIte, hcomp', hget', hSome, hComp, hBig,
                     Bool.false_eq_true, ↓reduceIte]
        · by_cases hEnd : pos + 5 + len32.toNat ≤ a.size
          · have hEnd' : pos + 5 + len32.toNat ≤ (a ++ b).size := by simp; omega
            rw [splitGrpcFramesLoop.eq_def (buf := a ++ b), splitGrpcFramesLoop.eq_def (buf := a)]
            simp only [hHdr, hHdr', ↓reduceDIte, hcomp', hget', hSome, hComp, hBig, hEnd, hEnd',
                       Bool.false_eq_true, ↓reduceIte]
            rw [ByteArray.extract_append_eq_extract_left a b hEnd]
            rw [splitGrpcFramesLoop_acc (buf := a ++ b), splitGrpcFramesLoop_acc (buf := a)]
            rw [splitGrpcFramesLoop_append a b maxB allowComp (pos + 5 + len32.toNat) hEnd]
            cases splitGrpcFramesLoop a maxB allowComp (pos + 5 + len32.toNat) #[] with
            | error e => rfl
            | ok pair =>
              rcases pair with ⟨xs, rem⟩
              simp only []
              cases splitGrpcFrames (rem ++ b) maxB allowComp with
              | error e => rfl
              | ok pair2 => simp [Array.append_assoc]
          · rw [splitGrpcFramesLoop.eq_def (buf := a)]
            simp only [hHdr, ↓reduceDIte, hSome, hComp, hBig, hEnd, Bool.false_eq_true, ↓reduceIte]
            rw [splitGrpcFramesLoop_eq_split_extract (a ++ b) maxB allowComp pos (by simp; omega)]
            rw [ByteArray.extract_append_tail a b hpos]
            cases splitGrpcFrames (a.extract pos a.size ++ b) maxB allowComp with
            | error e => rfl
            | ok pair => simp
  · rw [splitGrpcFramesLoop.eq_def (buf := a)]
    simp only [hHdr, ↓reduceDIte]
    rw [splitGrpcFramesLoop_eq_split_extract (a ++ b) maxB allowComp pos (by simp; omega)]
    rw [ByteArray.extract_append_tail a b hpos]
    cases splitGrpcFrames (a.extract pos a.size ++ b) maxB allowComp with
    | error e => rfl
    | ok pair => simp
termination_by a.size - pos
decreasing_by
  omega

/-- Core concatenation composition theorem for `splitGrpcFrames`. -/
theorem splitGrpcFrames_append (a b : ByteArray) (maxB : Nat) (allowComp : Bool) :
    splitGrpcFrames (a ++ b) maxB allowComp =
      match splitGrpcFrames a maxB allowComp with
      | .error e => .error e
      | .ok (xs, rem) =>
        match splitGrpcFrames (rem ++ b) maxB allowComp with
        | .error e => .error e
        | .ok (ys, rem') => .ok (xs ++ ys, rem') :=
  splitGrpcFramesLoop_append a b maxB allowComp 0 (Nat.zero_le _)

/-! ## 3. Arbitrary TCP Chunk-Split Equivalence Theorem -/

/-- Feeding ANY sequence of TCP byte chunks (including 1-byte fragmentation) incrementally
into `splitGrpcFrames` yields the exact same frames, remainder, or error as calling
`splitGrpcFrames` once on `concatChunks chunks`. -/
theorem splitGrpcFrames_feedChunks_eq (chunks : List ByteArray) (maxB : Nat) (allowComp : Bool) :
    feedChunks (splitGrpcFrames · maxB allowComp) chunks =
      splitGrpcFrames (concatChunks chunks) maxB allowComp :=
  feedChunks_eq_of_append
    (splitGrpcFrames · maxB allowComp)
    (splitGrpcFrames_empty maxB allowComp)
    (splitGrpcFrames_rem_idempotent · maxB allowComp)
    (fun a b => by
      rw [splitGrpcFrames_append]
      cases splitGrpcFrames a maxB allowComp with
      | error e => rfl
      | ok pair =>
        rcases pair with ⟨xs, rem⟩
        simp only []
        cases splitGrpcFrames (rem ++ b) maxB allowComp with
        | error e => rfl
        | ok pair2 => rcases pair2 with ⟨ys, rem'⟩; rfl)
    chunks

/-! ## 4. Encode / Decode Round-Trip Theorems -/

theorem encodeGrpcFrame_size {payload : ByteArray} {comp : Bool} {maxB : Nat} {frame : ByteArray}
    (h : encodeGrpcFrame payload comp maxB = some frame) :
    frame.size = 5 + payload.size := by
  unfold encodeGrpcFrame at h
  split at h
  · cases h
    simp [size_pushUInt32BE, ByteArray.size_emptyWithCapacity]
  · cases h

theorem splitGrpcFrames_encodeGrpcFrame (payload : ByteArray) (maxB : Nat) (allowComp : Bool)
    (hmax : payload.size ≤ maxB) (hu32 : payload.size < UInt32.size) :
    ∃ frame, encodeGrpcFrame payload false maxB = some frame ∧
      splitGrpcFrames frame maxB allowComp = .ok (#[payload], ByteArray.empty) := by
  have hcond : (payload.size ≤ maxB && payload.size < UInt32.size) = true := by
    simp [hmax, hu32]
  let hdr := pushUInt32BE ((ByteArray.emptyWithCapacity (5 + payload.size)).push 0) payload.size.toUInt32
  refine ⟨hdr ++ payload, ?_, ?_⟩
  · unfold encodeGrpcFrame; simp [hcond, hdr]
  · unfold splitGrpcFrames
    rw [splitGrpcFramesLoop.eq_def]
    have hhdrSz : hdr.size = 5 := by
      simp [hdr, size_pushUInt32BE, ByteArray.size_emptyWithCapacity]
    have h5 : 0 + 5 ≤ (hdr ++ payload).size := by simp [hhdrSz]
    simp only [h5, ↓reduceDIte]
    have hflag : (hdr ++ payload)[0]'(by simp [hhdrSz]; omega) = 0 := by
      rw [ByteArray.getElem_append_left (by simp [hhdrSz])]
      change (pushUInt32BE ((ByteArray.emptyWithCapacity (5 + payload.size)).push 0) payload.size.toUInt32)[0]'(by simp [size_pushUInt32BE, ByteArray.size_emptyWithCapacity]) = 0
      unfold pushUInt32BE
      rw [ByteArray.getElem_push_lt' _ _ (by simp [ByteArray.size_emptyWithCapacity]),
          ByteArray.getElem_push_lt' _ _ (by simp [ByteArray.size_emptyWithCapacity]),
          ByteArray.getElem_push_lt' _ _ (by simp [ByteArray.size_emptyWithCapacity]),
          ByteArray.getElem_push_lt' _ _ (by simp [ByteArray.size_emptyWithCapacity])]
      have h0 : (0 : Nat) = (ByteArray.emptyWithCapacity (5 + payload.size)).size := by
        simp [ByteArray.size_emptyWithCapacity]
      simp only [h0, ByteArray.getElem_push_eq']
    have hlen : getUInt32BE? (hdr ++ payload) (0 + 1) = some payload.size.toUInt32 := by
      rw [getUInt32BE?_append_left (by simp [hhdrSz])]
      have h1 : (0 + 1 : Nat) = ((ByteArray.emptyWithCapacity (5 + payload.size)).push 0).size := by
        simp [ByteArray.size_emptyWithCapacity]
      rw [h1]
      exact getUInt32BE?_pushUInt32BE _ _
    have hlenNat : payload.size.toUInt32.toNat = payload.size :=
      Nat.mod_eq_of_lt hu32
    have hEnd : 0 + 5 + payload.size.toUInt32.toNat ≤ (hdr ++ payload).size := by
      simp [hhdrSz, hlenNat]
    have hNotBig : ¬ (maxB < payload.size.toUInt32.toNat) := by omega
    simp only [hflag, hlen, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
               hNotBig, hEnd, ↓reduceDIte]
    have hpl : (hdr ++ payload).extract (0 + 5) (0 + 5 + payload.size.toUInt32.toNat) = payload := by
      rw [hlenNat, Nat.zero_add, ← hhdrSz]
      exact ByteArray.extract_append_right_exact hdr payload
    rw [hpl]
    rw [splitGrpcFramesLoop.eq_def]
    have hDone : ¬ (0 + 5 + payload.size.toUInt32.toNat + 5 ≤ (hdr ++ payload).size) := by
      simp [hhdrSz, hlenNat]
    have hRem : (hdr ++ payload).extract (0 + 5 + payload.size.toUInt32.toNat) (hdr ++ payload).size =
        ByteArray.empty :=
      ByteArray.extract_eq_empty_of_ge _ (by simp [hhdrSz, hlenNat])
    rw [dite_eq_right_of_eq_false (eq_false hDone), hRem]
    rfl

/-- Multi-frame round-trip: concatenating `N` encoded uncompressed gRPC frames and splitting
recovers the exact list of payloads with an empty trailing remainder. -/
theorem splitGrpcFrames_multi_roundtrip (payloads : List ByteArray) (maxB : Nat) (allowComp : Bool)
    (hBound : ∀ p ∈ payloads, p.size ≤ maxB ∧ p.size < UInt32.size) :
    ∃ wire,
      (payloads.mapM (fun p => encodeGrpcFrame p false maxB)).map concatChunks = some wire ∧
      splitGrpcFrames wire maxB allowComp = .ok (payloads.toArray, ByteArray.empty) := by
  induction payloads with
  | nil =>
    exact ⟨ByteArray.empty, rfl, splitGrpcFrames_empty maxB allowComp⟩
  | cons p ps ih =>
    have hp := hBound p (by simp)
    have hps : ∀ q ∈ ps, q.size ≤ maxB ∧ q.size < UInt32.size := fun q hq => hBound q (by simp [hq])
    obtain ⟨f, hfEnc, hfSplit⟩ := splitGrpcFrames_encodeGrpcFrame p maxB allowComp hp.1 hp.2
    obtain ⟨restWire, hRestEnc, hRestSplit⟩ := ih hps
    refine ⟨f ++ restWire, ?_, ?_⟩
    · simp only [List.mapM_cons, hfEnc]
      cases hmap : ps.mapM (fun p => encodeGrpcFrame p false maxB) with
      | none => simp [hmap] at hRestEnc
      | some fs =>
        simp only [hmap, Option.map_some, Option.some.injEq] at hRestEnc
        simp [concatChunks_cons, hRestEnc]
    · rw [splitGrpcFrames_append, hfSplit]
      simp only [ByteArray.append_empty_left, hRestSplit]
      simp

/-! ## 5. Bounds & Compression Enforcement Theorems -/

theorem encodeGrpcFrame_none_of_gt (payload : ByteArray) (comp : Bool) (maxB : Nat)
    (h : maxB < payload.size) :
    encodeGrpcFrame payload comp maxB = none := by
  unfold encodeGrpcFrame
  have : ¬ (payload.size ≤ maxB) := by omega
  simp [this]

theorem splitGrpcFrames_rejects_oversized (len32 : UInt32) (tail : ByteArray)
    (maxB : Nat) (allowComp : Bool) (hBig : maxB < len32.toNat) :
    let hdr := pushUInt32BE ((ByteArray.emptyWithCapacity 5).push 0) len32
    splitGrpcFrames (hdr ++ tail) maxB allowComp = .error (.frameTooLarge len32.toNat maxB) := by
  intro hdr
  unfold splitGrpcFrames
  rw [splitGrpcFramesLoop.eq_def]
  have hhdrSz : hdr.size = 5 := by simp [hdr, size_pushUInt32BE, ByteArray.size_emptyWithCapacity]
  have h5 : 0 + 5 ≤ (hdr ++ tail).size := by simp [hhdrSz]
  have hflag : (hdr ++ tail)[0]'(by simp [hhdrSz]; omega) = 0 := by
    rw [ByteArray.getElem_append_left (by simp [hhdrSz])]
    unfold hdr pushUInt32BE
    rw [ByteArray.getElem_push_lt' _ _ (by simp [ByteArray.size_emptyWithCapacity]),
        ByteArray.getElem_push_lt' _ _ (by simp [ByteArray.size_emptyWithCapacity]),
        ByteArray.getElem_push_lt' _ _ (by simp [ByteArray.size_emptyWithCapacity]),
        ByteArray.getElem_push_lt' _ _ (by simp [ByteArray.size_emptyWithCapacity])]
    have h0 : (0 : Nat) = (ByteArray.emptyWithCapacity 5).size := by
      simp [ByteArray.size_emptyWithCapacity]
    simp only [h0, ByteArray.getElem_push_eq']
  have hlen : getUInt32BE? (hdr ++ tail) (0 + 1) = some len32 := by
    rw [getUInt32BE?_append_left (by simp [hhdrSz])]
    have h1 : (0 + 1 : Nat) = ((ByteArray.emptyWithCapacity 5).push 0).size := by
      simp [ByteArray.size_emptyWithCapacity]
    rw [h1]
    exact getUInt32BE?_pushUInt32BE _ _
  simp only [h5, ↓reduceDIte, hflag, hlen, bne_self_eq_false, Bool.false_and, Bool.false_eq_true,
             ↓reduceIte, hBig]

theorem splitGrpcFrames_rejects_compressed (flag : UInt8) (len32 : UInt32) (tail : ByteArray)
    (maxB : Nat) (hComp : flag ≠ 0) :
    let hdr := pushUInt32BE ((ByteArray.emptyWithCapacity 5).push flag) len32
    splitGrpcFrames (hdr ++ tail) maxB false = .error (.compressedUnsupported flag) := by
  intro hdr
  unfold splitGrpcFrames
  rw [splitGrpcFramesLoop.eq_def]
  have hhdrSz : hdr.size = 5 := by simp [hdr, size_pushUInt32BE, ByteArray.size_emptyWithCapacity]
  have h5 : 0 + 5 ≤ (hdr ++ tail).size := by simp [hhdrSz]
  have hflag : (hdr ++ tail)[0]'(by simp [hhdrSz]; omega) = flag := by
    rw [ByteArray.getElem_append_left (by simp [hhdrSz])]
    unfold hdr pushUInt32BE
    rw [ByteArray.getElem_push_lt' _ _ (by simp [ByteArray.size_emptyWithCapacity]),
        ByteArray.getElem_push_lt' _ _ (by simp [ByteArray.size_emptyWithCapacity]),
        ByteArray.getElem_push_lt' _ _ (by simp [ByteArray.size_emptyWithCapacity]),
        ByteArray.getElem_push_lt' _ _ (by simp [ByteArray.size_emptyWithCapacity])]
    have h0 : (0 : Nat) = (ByteArray.emptyWithCapacity 5).size := by
      simp [ByteArray.size_emptyWithCapacity]
    simp only [h0, ByteArray.getElem_push_eq']
  have hlen : getUInt32BE? (hdr ++ tail) (0 + 1) = some len32 := by
    rw [getUInt32BE?_append_left (by simp [hhdrSz])]
    have h1 : (0 + 1 : Nat) = ((ByteArray.emptyWithCapacity 5).push flag).size := by
      simp [ByteArray.size_emptyWithCapacity]
    rw [h1]
    exact getUInt32BE?_pushUInt32BE _ _
  have hbne : (flag != 0) = true := bne_iff_ne.mpr hComp
  simp only [h5, ↓reduceDIte, hflag, hlen, hbne, Bool.not_false, Bool.and_self, ↓reduceIte]

private theorem splitGrpcFramesLoop_all_bounded (buf : ByteArray) (maxB : Nat) (allowComp : Bool)
    (pos : Nat) (acc frames : Array ByteArray) (rem : ByteArray)
    (hacc : ∀ f ∈ acc.toList, f.size ≤ maxB)
    (hloop : splitGrpcFramesLoop buf maxB allowComp pos acc = .ok (frames, rem)) :
    ∀ f ∈ frames.toList, f.size ≤ maxB := by
  rw [splitGrpcFramesLoop.eq_def] at hloop
  by_cases hHdr : pos + 5 ≤ buf.size
  · simp only [hHdr, ↓reduceDIte] at hloop
    cases hSome : getUInt32BE? buf (pos + 1) with
    | none =>
      rw [hSome] at hloop
      simp only [Except.ok.injEq, Prod.mk.injEq] at hloop
      rcases hloop with ⟨rfl, _⟩; exact hacc
    | some len32 =>
      rw [hSome] at hloop
      simp only [] at hloop
      by_cases hComp : (buf[pos]'(by omega) != 0 && !allowComp) = true
      · simp [hComp] at hloop
      · simp only [hComp, Bool.false_eq_true, ↓reduceIte] at hloop
        by_cases hBig : maxB < len32.toNat
        · simp [hBig] at hloop
        · simp only [hBig, ↓reduceIte] at hloop
          by_cases hEnd : pos + 5 + len32.toNat ≤ buf.size
          · simp only [hEnd, ↓reduceDIte] at hloop
            apply splitGrpcFramesLoop_all_bounded buf maxB allowComp
              (pos + 5 + len32.toNat) (acc.push (buf.extract (pos + 5) (pos + 5 + len32.toNat)))
              frames rem
            · intro f hf
              simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hf
              rcases hf with hf | rfl
              · exact hacc f hf
              · simp; omega
            · exact hloop
          · simp only [hEnd, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hloop
            rcases hloop with ⟨rfl, _⟩; exact hacc
  · simp only [hHdr, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hloop
    rcases hloop with ⟨rfl, _⟩; exact hacc
termination_by buf.size - pos
decreasing_by
  omega

/-- Every payload returned by `splitGrpcFrames` respects `payload.size ≤ maxFrameBytes`. -/
theorem splitGrpcFrames_all_bounded (buf : ByteArray) (maxB : Nat) (allowComp : Bool)
    (frames : Array ByteArray) (rem : ByteArray)
    (h : splitGrpcFrames buf maxB allowComp = .ok (frames, rem)) :
    ∀ f ∈ frames.toList, f.size ≤ maxB :=
  splitGrpcFramesLoop_all_bounded buf maxB allowComp 0 #[] frames rem (by simp) h

end NetCore.Spec.Grpc
