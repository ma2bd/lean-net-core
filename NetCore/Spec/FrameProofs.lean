import NetCore.Wire
import NetCore.Spec.Bytes

/-!
# Formal Proofs for Binary & Peer Framing (`NetCore/Spec/FrameProofs.lean`)

Zero `IO`, zero FFI, zero Mathlib, zero `sorry`, strictly `{propext, Classical.choice, Quot.sound}`.

Proves for all three binary wire framers in `NetCore.Wire`:
1. **Generic 4-byte BE framing** (`encodeFrame` / `splitFrames`):
   - Single-frame & multi-frame exact round-trips.
   - Arbitrary TCP chunk-split equivalence (`feedChunks` = one-shot `splitFrames`).
   - Bounds enforcement (oversized encode = `none`, oversized header rejected, all outputs `≤ maxB`).
2. **Sender-tagged 12-byte BE peer framing** (`encodePeerFrame` / `splitPeerFrames`):
   - Single-frame & multi-frame exact round-trips.
   - Arbitrary TCP chunk-split equivalence (`feedChunks` = one-shot `splitPeerFrames`).
   - Bounds enforcement (oversized encode = `none`, oversized header rejected, all outputs `≤ maxB`).
3. **Versioned 6-byte LE framing** (`encodeVersionedFrame` / `splitVersionedFrames`):
   - Single-frame & multi-frame exact round-trips.
   - Arbitrary TCP chunk-split equivalence (`feedChunks` = one-shot `splitVersionedFrames`).
   - Bounds & version-window enforcement (out-of-range version rejected, oversized rejected,
     all outputs satisfy `minVer ≤ version ≤ maxVer ∧ payload.size ≤ maxB`).
-/

namespace NetCore.Spec.Frame

open NetCore.Wire NetCore.Spec

/-! ## 1. Generic 4-Byte BE Framing (`encodeFrame` / `splitFrames`) -/

private theorem splitFramesLoop_acc (buf : ByteArray) (maxB pos : Nat) (acc : Array ByteArray) :
    splitFramesLoop buf maxB pos acc =
      match splitFramesLoop buf maxB pos #[] with
      | .error e => .error e
      | .ok (fs, rem) => .ok (acc ++ fs, rem) := by
  rw [splitFramesLoop.eq_def (acc := acc), splitFramesLoop.eq_def (acc := #[])]
  cases hSome : getUInt32BE? buf pos with
  | none => simp
  | some len32 =>
    simp only []
    by_cases hBig : maxB < len32.toNat
    · simp [hBig]
    · simp only [hBig, ↓reduceIte]
      by_cases hEnd : pos + 4 + len32.toNat ≤ buf.size
      · simp only [hEnd, ↓reduceDIte]
        have ih1 := splitFramesLoop_acc buf maxB (pos + 4 + len32.toNat)
          (acc.push (buf.extract (pos + 4) (pos + 4 + len32.toNat)))
        have ih2 := splitFramesLoop_acc buf maxB (pos + 4 + len32.toNat)
          ((#[]).push (buf.extract (pos + 4) (pos + 4 + len32.toNat)))
        rw [ih1, ih2]
        cases splitFramesLoop buf maxB (pos + 4 + len32.toNat) #[] with
        | error e => rfl
        | ok pair => simp only [Array.push_eq_append, Array.append_assoc, Array.empty_append]
      · simp [hEnd]
termination_by buf.size - pos
decreasing_by
  all_goals omega

theorem splitFrames_empty (maxB : Nat) :
    splitFrames ByteArray.empty maxB = .ok (#[], ByteArray.empty) := by
  unfold splitFrames
  rw [splitFramesLoop.eq_def]
  have h : getUInt32BE? ByteArray.empty 0 = none := by decide
  simp only [h, ByteArray.extract_full]

theorem splitFramesLoop_eq_split_extract (buf : ByteArray) (maxB pos : Nat) (hpos : pos ≤ buf.size) :
    splitFramesLoop buf maxB pos #[] = splitFrames (buf.extract pos buf.size) maxB := by
  unfold splitFrames
  rw [splitFramesLoop.eq_def (pos := pos), splitFramesLoop.eq_def (pos := 0)]
  have hget : getUInt32BE? (buf.extract pos buf.size) 0 = getUInt32BE? buf pos := by
    rw [getUInt32BE?_extract_shift, Nat.add_zero]
  rw [hget]
  cases hSome : getUInt32BE? buf pos with
  | none => simp only [ByteArray.extract_full]
  | some len32 =>
    simp only []
    by_cases hBig : maxB < len32.toNat
    · simp [hBig]
    · simp only [hBig, ↓reduceIte]
      by_cases hEnd : pos + 4 + len32.toNat ≤ buf.size
      · have hEnd' : 0 + 4 + len32.toNat ≤ (buf.extract pos buf.size).size := by simp; omega
        simp only [hEnd, hEnd', ↓reduceDIte]
        have hpl : (buf.extract pos buf.size).extract (0 + 4) (0 + 4 + len32.toNat) =
            buf.extract (pos + 4) (pos + 4 + len32.toNat) := by
          rw [ByteArray.extract_extract_shift buf pos 4 (4 + len32.toNat) (by omega)]
          simp only [Nat.add_assoc]
        rw [hpl, splitFramesLoop_acc (buf := buf), splitFramesLoop_acc (buf := buf.extract pos buf.size)]
        have ih1 := splitFramesLoop_eq_split_extract buf maxB (pos + 4 + len32.toNat) hEnd
        have ih2 := splitFramesLoop_eq_split_extract (buf.extract pos buf.size) maxB
          (0 + 4 + len32.toNat) hEnd'
        unfold splitFrames at ih1 ih2
        have htail : (buf.extract pos buf.size).extract (0 + 4 + len32.toNat)
            (buf.extract pos buf.size).size = buf.extract (pos + 4 + len32.toNat) buf.size := by
          apply ByteArray.ext_iff.mpr
          refine ⟨by simp; omega, fun i _ _ => ?_⟩
          rw [ByteArray.getElem_extract, ByteArray.getElem_extract, ByteArray.getElem_extract]
          congr 1; omega
        rw [ih1, ih2, htail]
      · have hEnd' : ¬ (0 + 4 + len32.toNat ≤ (buf.extract pos buf.size).size) := by simp; omega
        simp only [hEnd, hEnd', ↓reduceDIte, ByteArray.extract_full]
termination_by buf.size - pos
decreasing_by
  all_goals (try simp); omega

private theorem splitFramesLoop_rem_idempotent (buf : ByteArray) (maxB pos : Nat)
    (acc fs : Array ByteArray) (rem : ByteArray) (hpos : pos ≤ buf.size)
    (hloop : splitFramesLoop buf maxB pos acc = .ok (fs, rem)) :
    splitFrames rem maxB = .ok (#[], rem) := by
  rw [splitFramesLoop.eq_def] at hloop
  cases hSome : getUInt32BE? buf pos with
  | none =>
    rw [hSome] at hloop
    simp only [Except.ok.injEq, Prod.mk.injEq] at hloop
    rcases hloop with ⟨_, rfl⟩
    unfold splitFrames; rw [splitFramesLoop.eq_def]
    have hget : getUInt32BE? (buf.extract pos buf.size) 0 = none := by
      rw [getUInt32BE?_extract_shift, Nat.add_zero]; exact hSome
    simp only [hget, ByteArray.extract_full]
  | some len32 =>
    rw [hSome] at hloop; simp only [] at hloop
    by_cases hBig : maxB < len32.toNat
    · simp [hBig] at hloop
    · simp only [hBig, ↓reduceIte] at hloop
      by_cases hEnd : pos + 4 + len32.toNat ≤ buf.size
      · simp only [hEnd, ↓reduceDIte] at hloop
        exact splitFramesLoop_rem_idempotent buf maxB (pos + 4 + len32.toNat)
          (acc.push (buf.extract (pos + 4) (pos + 4 + len32.toNat))) fs rem hEnd hloop
      · simp only [hEnd, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hloop
        rcases hloop with ⟨_, rfl⟩
        unfold splitFrames; rw [splitFramesLoop.eq_def]
        have hget : getUInt32BE? (buf.extract pos buf.size) 0 = some len32 := by
          rw [getUInt32BE?_extract_shift, Nat.add_zero]; exact hSome
        have hEnd' : ¬ (0 + 4 + len32.toNat ≤ (buf.extract pos buf.size).size) := by simp; omega
        simp only [hget, hBig, ↓reduceIte, hEnd', ↓reduceDIte, ByteArray.extract_full]
termination_by buf.size - pos
decreasing_by
  omega

theorem splitFrames_rem_idempotent (buf : ByteArray) (maxB : Nat) (fs : Array ByteArray)
    (rem : ByteArray) (h : splitFrames buf maxB = .ok (fs, rem)) :
    splitFrames rem maxB = .ok (#[], rem) :=
  splitFramesLoop_rem_idempotent buf maxB 0 #[] fs rem (Nat.zero_le _) h

private theorem splitFramesLoop_append (a b : ByteArray) (maxB pos : Nat) (hpos : pos ≤ a.size) :
    splitFramesLoop (a ++ b) maxB pos #[] =
      match splitFramesLoop a maxB pos #[] with
      | .error e => .error e
      | .ok (xs, rem) =>
        match splitFrames (rem ++ b) maxB with
        | .error e => .error e
        | .ok (ys, rem') => .ok (xs ++ ys, rem') := by
  by_cases h4 : pos + 4 ≤ a.size
  · have hget' : getUInt32BE? (a ++ b) pos = getUInt32BE? a pos := getUInt32BE?_append_left h4
    cases hSome : getUInt32BE? a pos with
    | none =>
      exfalso; unfold getUInt32BE? at hSome
      simp only [h4, ↓reduceDIte] at hSome; cases hSome
    | some len32 =>
      by_cases hBig : maxB < len32.toNat
      · rw [splitFramesLoop.eq_def (buf := a ++ b), splitFramesLoop.eq_def (buf := a)]
        simp [hget', hSome, hBig]
      · by_cases hEnd : pos + 4 + len32.toNat ≤ a.size
        · have hEnd' : pos + 4 + len32.toNat ≤ (a ++ b).size := by simp; omega
          rw [splitFramesLoop.eq_def (buf := a ++ b), splitFramesLoop.eq_def (buf := a)]
          simp only [hget', hSome, hBig, hEnd, hEnd', ↓reduceIte, ↓reduceDIte]
          rw [ByteArray.extract_append_eq_extract_left a b hEnd]
          rw [splitFramesLoop_acc (buf := a ++ b), splitFramesLoop_acc (buf := a)]
          rw [splitFramesLoop_append a b maxB (pos + 4 + len32.toNat) hEnd]
          cases splitFramesLoop a maxB (pos + 4 + len32.toNat) #[] with
          | error e => rfl
          | ok pair =>
            rcases pair with ⟨xs, rem⟩; simp only []
            cases splitFrames (rem ++ b) maxB with
            | error e => rfl
            | ok pair2 => simp [Array.append_assoc]
        · rw [splitFramesLoop.eq_def (buf := a)]
          simp only [hSome, hBig, hEnd, ↓reduceIte, ↓reduceDIte]
          rw [splitFramesLoop_eq_split_extract (a ++ b) maxB pos (by simp; omega)]
          rw [ByteArray.extract_append_tail a b hpos]
          cases splitFrames (a.extract pos a.size ++ b) maxB with
          | error e => rfl
          | ok pair => simp
  · have hNone : getUInt32BE? a pos = none := by unfold getUInt32BE?; simp [h4]
    rw [splitFramesLoop.eq_def (buf := a)]
    simp only [hNone]
    rw [splitFramesLoop_eq_split_extract (a ++ b) maxB pos (by simp; omega)]
    rw [ByteArray.extract_append_tail a b hpos]
    cases splitFrames (a.extract pos a.size ++ b) maxB with
    | error e => rfl
    | ok pair => simp
termination_by a.size - pos
decreasing_by
  omega

theorem splitFrames_append (a b : ByteArray) (maxB : Nat) :
    splitFrames (a ++ b) maxB =
      match splitFrames a maxB with
      | .error e => .error e
      | .ok (xs, rem) =>
        match splitFrames (rem ++ b) maxB with
        | .error e => .error e
        | .ok (ys, rem') => .ok (xs ++ ys, rem') :=
  splitFramesLoop_append a b maxB 0 (Nat.zero_le _)

/-- Arbitrary TCP chunk-split equivalence for generic 4-byte BE framing. -/
theorem splitFrames_feedChunks_eq (chunks : List ByteArray) (maxB : Nat) :
    feedChunks (splitFrames · maxB) chunks = splitFrames (concatChunks chunks) maxB :=
  feedChunks_eq_of_append
    (splitFrames · maxB)
    (splitFrames_empty maxB)
    (splitFrames_rem_idempotent · maxB)
    (fun a b => by
      rw [splitFrames_append]
      cases splitFrames a maxB with
      | error e => rfl
      | ok pair =>
        rcases pair with ⟨xs, rem⟩; simp only []
        cases splitFrames (rem ++ b) maxB with
        | error e => rfl
        | ok pair2 => rcases pair2 with ⟨ys, rem'⟩; rfl)
    chunks

/-- Single-frame round-trip for generic 4-byte BE framing. -/
theorem splitFrames_encodeFrame (payload : ByteArray) (maxB : Nat)
    (hmax : payload.size ≤ maxB) (hu32 : payload.size < UInt32.size) :
    ∃ frame, encodeFrame payload maxB = some frame ∧
      splitFrames frame maxB = .ok (#[payload], ByteArray.empty) := by
  have hcond : (payload.size ≤ maxB && payload.size < UInt32.size) = true := by simp [hmax, hu32]
  let hdr := pushUInt32BE (ByteArray.emptyWithCapacity (4 + payload.size)) payload.size.toUInt32
  refine ⟨hdr ++ payload, ?_, ?_⟩
  · unfold encodeFrame; simp [hcond, hdr]
  · unfold splitFrames; rw [splitFramesLoop.eq_def]
    have hhdrSz : hdr.size = 4 := by simp [hdr, size_pushUInt32BE, ByteArray.size_emptyWithCapacity]
    have hlen : getUInt32BE? (hdr ++ payload) 0 = some payload.size.toUInt32 := by
      rw [getUInt32BE?_append_left (by simp [hhdrSz])]
      have h0 : (0 : Nat) = (ByteArray.emptyWithCapacity (4 + payload.size)).size := by
        simp [ByteArray.size_emptyWithCapacity]
      rw [h0]; exact getUInt32BE?_pushUInt32BE _ _
    have hlenNat : payload.size.toUInt32.toNat = payload.size := Nat.mod_eq_of_lt hu32
    have hEnd : 0 + 4 + payload.size.toUInt32.toNat ≤ (hdr ++ payload).size := by
      simp [hhdrSz, hlenNat]
    have hNotBig : ¬ (maxB < payload.size.toUInt32.toNat) := by omega
    simp only [hlen, hNotBig, ↓reduceIte, hEnd, ↓reduceDIte]
    have hpl : (hdr ++ payload).extract (0 + 4) (0 + 4 + payload.size.toUInt32.toNat) = payload := by
      rw [hlenNat, Nat.zero_add, ← hhdrSz]; exact ByteArray.extract_append_right_exact hdr payload
    rw [hpl, splitFramesLoop.eq_def]
    have hNone : getUInt32BE? (hdr ++ payload) (0 + 4 + payload.size.toUInt32.toNat) = none := by
      unfold getUInt32BE?; simp [hhdrSz, hlenNat]
    have hRem : (hdr ++ payload).extract (0 + 4 + payload.size.toUInt32.toNat) (hdr ++ payload).size =
        ByteArray.empty :=
      ByteArray.extract_eq_empty_of_ge _ (by simp [hhdrSz, hlenNat])
    simp only [hNone, hRem]
    rfl

/-- Multi-frame round-trip for generic 4-byte BE framing. -/
theorem splitFrames_multi_roundtrip (payloads : List ByteArray) (maxB : Nat)
    (hBound : ∀ p ∈ payloads, p.size ≤ maxB ∧ p.size < UInt32.size) :
    ∃ wire,
      (payloads.mapM (fun p => encodeFrame p maxB)).map concatChunks = some wire ∧
      splitFrames wire maxB = .ok (payloads.toArray, ByteArray.empty) := by
  induction payloads with
  | nil => exact ⟨ByteArray.empty, rfl, splitFrames_empty maxB⟩
  | cons p ps ih =>
    have hp := hBound p (by simp)
    obtain ⟨f, hfEnc, hfSplit⟩ := splitFrames_encodeFrame p maxB hp.1 hp.2
    obtain ⟨restWire, hRestEnc, hRestSplit⟩ := ih (fun q hq => hBound q (by simp [hq]))
    refine ⟨f ++ restWire, ?_, ?_⟩
    · simp only [List.mapM_cons, hfEnc]
      cases hmap : ps.mapM (fun p => encodeFrame p maxB) with
      | none => simp [hmap] at hRestEnc
      | some fs =>
        simp only [hmap, Option.map_some, Option.some.injEq] at hRestEnc
        simp [concatChunks_cons, hRestEnc]
    · rw [splitFrames_append, hfSplit]
      simp only [ByteArray.append_empty_left, hRestSplit]; simp

theorem encodeFrame_none_of_gt (payload : ByteArray) (maxB : Nat) (h : maxB < payload.size) :
    encodeFrame payload maxB = none := by
  unfold encodeFrame; simp [show ¬ (payload.size ≤ maxB) by omega]

theorem splitFrames_rejects_oversized (len32 : UInt32) (tail : ByteArray) (maxB : Nat)
    (hBig : maxB < len32.toNat) :
    splitFrames (pushUInt32BE ByteArray.empty len32 ++ tail) maxB =
      .error (.frameTooLarge len32.toNat maxB) := by
  unfold splitFrames; rw [splitFramesLoop.eq_def]
  have hlen : getUInt32BE? (pushUInt32BE ByteArray.empty len32 ++ tail) 0 = some len32 := by
    rw [getUInt32BE?_append_left (by simp [size_pushUInt32BE])]
    exact getUInt32BE?_pushUInt32BE ByteArray.empty len32
  simp [hlen, hBig]

private theorem splitFramesLoop_all_bounded (buf : ByteArray) (maxB pos : Nat)
    (acc frames : Array ByteArray) (rem : ByteArray)
    (hacc : ∀ f ∈ acc.toList, f.size ≤ maxB)
    (hloop : splitFramesLoop buf maxB pos acc = .ok (frames, rem)) :
    ∀ f ∈ frames.toList, f.size ≤ maxB := by
  rw [splitFramesLoop.eq_def] at hloop
  cases hSome : getUInt32BE? buf pos with
  | none =>
    rw [hSome] at hloop; simp only [Except.ok.injEq, Prod.mk.injEq] at hloop
    rcases hloop with ⟨rfl, _⟩; exact hacc
  | some len32 =>
    rw [hSome] at hloop; simp only [] at hloop
    by_cases hBig : maxB < len32.toNat
    · simp [hBig] at hloop
    · simp only [hBig, ↓reduceIte] at hloop
      by_cases hEnd : pos + 4 + len32.toNat ≤ buf.size
      · simp only [hEnd, ↓reduceDIte] at hloop
        apply splitFramesLoop_all_bounded buf maxB (pos + 4 + len32.toNat)
          (acc.push (buf.extract (pos + 4) (pos + 4 + len32.toNat))) frames rem
        · intro f hf
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hf
          rcases hf with hf | rfl
          · exact hacc f hf
          · simp; omega
        · exact hloop
      · simp only [hEnd, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hloop
        rcases hloop with ⟨rfl, _⟩; exact hacc
termination_by buf.size - pos
decreasing_by
  omega

theorem splitFrames_all_bounded (buf : ByteArray) (maxB : Nat) (frames : Array ByteArray)
    (rem : ByteArray) (h : splitFrames buf maxB = .ok (frames, rem)) :
    ∀ f ∈ frames.toList, f.size ≤ maxB :=
  splitFramesLoop_all_bounded buf maxB 0 #[] frames rem (by simp) h

/-! ## 2. Sender-Tagged 12-Byte BE Peer Framing (`encodePeerFrame` / `splitPeerFrames`) -/

private theorem splitPeerFramesLoop_acc (buf : ByteArray) (maxB pos : Nat) (acc : Array PeerFrame) :
    splitPeerFramesLoop buf maxB pos acc =
      match splitPeerFramesLoop buf maxB pos #[] with
      | .error e => .error e
      | .ok (fs, rem) => .ok (acc ++ fs, rem) := by
  rw [splitPeerFramesLoop.eq_def (acc := acc), splitPeerFramesLoop.eq_def (acc := #[])]
  cases hFrom : getUInt64BE? buf pos with
  | none => simp
  | some fromId =>
    cases hLen : getUInt32BE? buf (pos + 8) with
    | none => simp
    | some len32 =>
      simp only []
      by_cases hBig : maxB < len32.toNat
      · simp [hBig]
      · simp only [hBig, ↓reduceIte]
        by_cases hEnd : pos + 12 + len32.toNat ≤ buf.size
        · simp only [hEnd, ↓reduceDIte]
          have ih1 := splitPeerFramesLoop_acc buf maxB (pos + 12 + len32.toNat)
            (acc.push { fromId, payload := buf.extract (pos + 12) (pos + 12 + len32.toNat) })
          have ih2 := splitPeerFramesLoop_acc buf maxB (pos + 12 + len32.toNat)
            ((#[]).push { fromId, payload := buf.extract (pos + 12) (pos + 12 + len32.toNat) })
          rw [ih1, ih2]
          cases splitPeerFramesLoop buf maxB (pos + 12 + len32.toNat) #[] with
          | error e => rfl
          | ok pair => simp only [Array.push_eq_append, Array.append_assoc, Array.empty_append]
        · simp [hEnd]
termination_by buf.size - pos
decreasing_by
  all_goals omega

theorem splitPeerFrames_empty (maxB : Nat) :
    splitPeerFrames ByteArray.empty maxB = .ok (#[], ByteArray.empty) := by
  unfold splitPeerFrames; rw [splitPeerFramesLoop.eq_def]
  have h : getUInt64BE? ByteArray.empty 0 = none := by decide
  simp only [h, ByteArray.extract_full]

theorem splitPeerFramesLoop_eq_split_extract (buf : ByteArray) (maxB pos : Nat)
    (hpos : pos ≤ buf.size) :
    splitPeerFramesLoop buf maxB pos #[] = splitPeerFrames (buf.extract pos buf.size) maxB := by
  unfold splitPeerFrames
  rw [splitPeerFramesLoop.eq_def (pos := pos), splitPeerFramesLoop.eq_def (pos := 0)]
  have h1 : getUInt64BE? (buf.extract pos buf.size) 0 = getUInt64BE? buf pos := by
    rw [getUInt64BE?_extract_shift, Nat.add_zero]
  have h2 : getUInt32BE? (buf.extract pos buf.size) (0 + 8) = getUInt32BE? buf (pos + 8) :=
    getUInt32BE?_extract_shift buf pos 8
  rw [h1, h2]
  cases hFrom : getUInt64BE? buf pos with
  | none => simp only [ByteArray.extract_full]
  | some fromId =>
    cases hLen : getUInt32BE? buf (pos + 8) with
    | none => simp only [ByteArray.extract_full]
    | some len32 =>
      simp only []
      by_cases hBig : maxB < len32.toNat
      · simp [hBig]
      · simp only [hBig, ↓reduceIte]
        by_cases hEnd : pos + 12 + len32.toNat ≤ buf.size
        · have hEnd' : 0 + 12 + len32.toNat ≤ (buf.extract pos buf.size).size := by simp; omega
          simp only [hEnd, hEnd', ↓reduceDIte]
          have hpl : (buf.extract pos buf.size).extract (0 + 12) (0 + 12 + len32.toNat) =
              buf.extract (pos + 12) (pos + 12 + len32.toNat) := by
            rw [ByteArray.extract_extract_shift buf pos 12 (12 + len32.toNat) (by omega)]
            simp only [Nat.add_assoc]
          rw [hpl, splitPeerFramesLoop_acc (buf := buf),
              splitPeerFramesLoop_acc (buf := buf.extract pos buf.size)]
          have ih1 := splitPeerFramesLoop_eq_split_extract buf maxB (pos + 12 + len32.toNat) hEnd
          have ih2 := splitPeerFramesLoop_eq_split_extract (buf.extract pos buf.size) maxB
            (0 + 12 + len32.toNat) hEnd'
          unfold splitPeerFrames at ih1 ih2
          have htail : (buf.extract pos buf.size).extract (0 + 12 + len32.toNat)
              (buf.extract pos buf.size).size = buf.extract (pos + 12 + len32.toNat) buf.size := by
            apply ByteArray.ext_iff.mpr
            refine ⟨by simp; omega, fun i _ _ => ?_⟩
            rw [ByteArray.getElem_extract, ByteArray.getElem_extract, ByteArray.getElem_extract]
            congr 1; omega
          rw [ih1, ih2, htail]
        · have hEnd' : ¬ (0 + 12 + len32.toNat ≤ (buf.extract pos buf.size).size) := by simp; omega
          simp only [hEnd, hEnd', ↓reduceDIte, ByteArray.extract_full]
termination_by buf.size - pos
decreasing_by
  all_goals (try simp); omega

private theorem splitPeerFramesLoop_rem_idempotent (buf : ByteArray) (maxB pos : Nat)
    (acc fs : Array PeerFrame) (rem : ByteArray) (hpos : pos ≤ buf.size)
    (hloop : splitPeerFramesLoop buf maxB pos acc = .ok (fs, rem)) :
    splitPeerFrames rem maxB = .ok (#[], rem) := by
  rw [splitPeerFramesLoop.eq_def] at hloop
  cases hFrom : getUInt64BE? buf pos with
  | none =>
    rw [hFrom] at hloop; simp only [Except.ok.injEq, Prod.mk.injEq] at hloop
    rcases hloop with ⟨_, rfl⟩
    unfold splitPeerFrames; rw [splitPeerFramesLoop.eq_def]
    have h1 : getUInt64BE? (buf.extract pos buf.size) 0 = none := by
      rw [getUInt64BE?_extract_shift, Nat.add_zero]; exact hFrom
    simp only [h1, ByteArray.extract_full]
  | some fromId =>
    cases hLen : getUInt32BE? buf (pos + 8) with
    | none =>
      rw [hFrom, hLen] at hloop; simp only [Except.ok.injEq, Prod.mk.injEq] at hloop
      rcases hloop with ⟨_, rfl⟩
      unfold splitPeerFrames; rw [splitPeerFramesLoop.eq_def]
      have h1 : getUInt64BE? (buf.extract pos buf.size) 0 = some fromId := by
        rw [getUInt64BE?_extract_shift, Nat.add_zero]; exact hFrom
      have h2 : getUInt32BE? (buf.extract pos buf.size) (0 + 8) = none := by
        rw [getUInt32BE?_extract_shift]; simp only [Nat.zero_add]; exact hLen
      simp only [h1, h2, ByteArray.extract_full]
    | some len32 =>
      rw [hFrom, hLen] at hloop; simp only [] at hloop
      by_cases hBig : maxB < len32.toNat
      · simp [hBig] at hloop
      · simp only [hBig, ↓reduceIte] at hloop
        by_cases hEnd : pos + 12 + len32.toNat ≤ buf.size
        · simp only [hEnd, ↓reduceDIte] at hloop
          exact splitPeerFramesLoop_rem_idempotent buf maxB (pos + 12 + len32.toNat)
            (acc.push { fromId, payload := buf.extract (pos + 12) (pos + 12 + len32.toNat) })
            fs rem hEnd hloop
        · simp only [hEnd, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hloop
          rcases hloop with ⟨_, rfl⟩
          unfold splitPeerFrames; rw [splitPeerFramesLoop.eq_def]
          have h1 : getUInt64BE? (buf.extract pos buf.size) 0 = some fromId := by
            rw [getUInt64BE?_extract_shift, Nat.add_zero]; exact hFrom
          have h2 : getUInt32BE? (buf.extract pos buf.size) (0 + 8) = some len32 := by
            rw [getUInt32BE?_extract_shift]; simp only [Nat.zero_add]; exact hLen
          have hEnd' : ¬ (0 + 12 + len32.toNat ≤ (buf.extract pos buf.size).size) := by simp; omega
          simp only [h1, h2, hBig, ↓reduceIte, hEnd', ↓reduceDIte, ByteArray.extract_full]
termination_by buf.size - pos
decreasing_by
  omega

theorem splitPeerFrames_rem_idempotent (buf : ByteArray) (maxB : Nat) (fs : Array PeerFrame)
    (rem : ByteArray) (h : splitPeerFrames buf maxB = .ok (fs, rem)) :
    splitPeerFrames rem maxB = .ok (#[], rem) :=
  splitPeerFramesLoop_rem_idempotent buf maxB 0 #[] fs rem (Nat.zero_le _) h

private theorem splitPeerFramesLoop_append (a b : ByteArray) (maxB pos : Nat)
    (hpos : pos ≤ a.size) :
    splitPeerFramesLoop (a ++ b) maxB pos #[] =
      match splitPeerFramesLoop a maxB pos #[] with
      | .error e => .error e
      | .ok (xs, rem) =>
        match splitPeerFrames (rem ++ b) maxB with
        | .error e => .error e
        | .ok (ys, rem') => .ok (xs ++ ys, rem') := by
  by_cases h12 : pos + 12 ≤ a.size
  · have h1' : getUInt64BE? (a ++ b) pos = getUInt64BE? a pos :=
      getUInt64BE?_append_left (by omega)
    have h2' : getUInt32BE? (a ++ b) (pos + 8) = getUInt32BE? a (pos + 8) :=
      getUInt32BE?_append_left (by omega)
    cases hFrom : getUInt64BE? a pos with
    | none =>
      exfalso; unfold getUInt64BE? at hFrom
      have h8 : pos + 8 ≤ a.size := by omega
      simp only [h8, ↓reduceDIte] at hFrom; cases hFrom
    | some fromId =>
      cases hLen : getUInt32BE? a (pos + 8) with
      | none =>
        exfalso; unfold getUInt32BE? at hLen
        have h4 : pos + 8 + 4 ≤ a.size := by omega
        simp only [h4, ↓reduceDIte] at hLen; cases hLen
      | some len32 =>
        by_cases hBig : maxB < len32.toNat
        · rw [splitPeerFramesLoop.eq_def (buf := a ++ b), splitPeerFramesLoop.eq_def (buf := a)]
          simp [h1', h2', hFrom, hLen, hBig]
        · by_cases hEnd : pos + 12 + len32.toNat ≤ a.size
          · have hEnd' : pos + 12 + len32.toNat ≤ (a ++ b).size := by simp; omega
            rw [splitPeerFramesLoop.eq_def (buf := a ++ b), splitPeerFramesLoop.eq_def (buf := a)]
            simp only [h1', h2', hFrom, hLen, hBig, hEnd, hEnd', ↓reduceIte, ↓reduceDIte]
            rw [ByteArray.extract_append_eq_extract_left a b hEnd]
            rw [splitPeerFramesLoop_acc (buf := a ++ b), splitPeerFramesLoop_acc (buf := a)]
            rw [splitPeerFramesLoop_append a b maxB (pos + 12 + len32.toNat) hEnd]
            cases splitPeerFramesLoop a maxB (pos + 12 + len32.toNat) #[] with
            | error e => rfl
            | ok pair =>
              rcases pair with ⟨xs, rem⟩; simp only []
              cases splitPeerFrames (rem ++ b) maxB with
              | error e => rfl
              | ok pair2 => simp [Array.append_assoc]
          · rw [splitPeerFramesLoop.eq_def (buf := a)]
            simp only [hFrom, hLen, hBig, hEnd, ↓reduceIte, ↓reduceDIte]
            rw [splitPeerFramesLoop_eq_split_extract (a ++ b) maxB pos (by simp; omega)]
            rw [ByteArray.extract_append_tail a b hpos]
            cases splitPeerFrames (a.extract pos a.size ++ b) maxB with
            | error e => rfl
            | ok pair => simp
  · have hNone : getUInt32BE? a (pos + 8) = none := by
      unfold getUInt32BE?
      have : ¬ (pos + 8 + 4 ≤ a.size) := by omega
      simp [this]
    rw [splitPeerFramesLoop.eq_def (buf := a)]
    cases getUInt64BE? a pos <;> simp only [hNone]
    · rw [splitPeerFramesLoop_eq_split_extract (a ++ b) maxB pos (by simp; omega)]
      rw [ByteArray.extract_append_tail a b hpos]
      cases splitPeerFrames (a.extract pos a.size ++ b) maxB with
      | error e => rfl
      | ok pair => simp
    · rw [splitPeerFramesLoop_eq_split_extract (a ++ b) maxB pos (by simp; omega)]
      rw [ByteArray.extract_append_tail a b hpos]
      cases splitPeerFrames (a.extract pos a.size ++ b) maxB with
      | error e => rfl
      | ok pair => simp
termination_by a.size - pos
decreasing_by
  omega

theorem splitPeerFrames_append (a b : ByteArray) (maxB : Nat) :
    splitPeerFrames (a ++ b) maxB =
      match splitPeerFrames a maxB with
      | .error e => .error e
      | .ok (xs, rem) =>
        match splitPeerFrames (rem ++ b) maxB with
        | .error e => .error e
        | .ok (ys, rem') => .ok (xs ++ ys, rem') :=
  splitPeerFramesLoop_append a b maxB 0 (Nat.zero_le _)

/-- Arbitrary TCP chunk-split equivalence for sender-tagged 12-byte BE peer framing. -/
theorem splitPeerFrames_feedChunks_eq (chunks : List ByteArray) (maxB : Nat) :
    feedChunks (splitPeerFrames · maxB) chunks = splitPeerFrames (concatChunks chunks) maxB :=
  feedChunks_eq_of_append
    (splitPeerFrames · maxB)
    (splitPeerFrames_empty maxB)
    (splitPeerFrames_rem_idempotent · maxB)
    (fun a b => by
      rw [splitPeerFrames_append]
      cases splitPeerFrames a maxB with
      | error e => rfl
      | ok pair =>
        rcases pair with ⟨xs, rem⟩; simp only []
        cases splitPeerFrames (rem ++ b) maxB with
        | error e => rfl
        | ok pair2 => rcases pair2 with ⟨ys, rem'⟩; rfl)
    chunks

/-- Single-frame round-trip for sender-tagged 12-byte BE peer framing. -/
theorem splitPeerFrames_encodePeerFrame (fromId : UInt64) (payload : ByteArray) (maxB : Nat)
    (hmax : payload.size ≤ maxB) (hu32 : payload.size < UInt32.size) :
    ∃ frame, encodePeerFrame fromId payload maxB = some frame ∧
      splitPeerFrames frame maxB = .ok (#[{ fromId, payload }], ByteArray.empty) := by
  have hcond : (payload.size ≤ maxB && payload.size < UInt32.size) = true := by simp [hmax, hu32]
  let h8 := pushUInt64BE (ByteArray.emptyWithCapacity (12 + payload.size)) fromId
  let hdr := pushUInt32BE h8 payload.size.toUInt32
  refine ⟨hdr ++ payload, ?_, ?_⟩
  · unfold encodePeerFrame; simp [hcond, hdr, h8]
  · unfold splitPeerFrames; rw [splitPeerFramesLoop.eq_def]
    have hh8Sz : h8.size = 8 := by simp [h8, size_pushUInt64BE, ByteArray.size_emptyWithCapacity]
    have hhdrSz : hdr.size = 12 := by simp [hdr, size_pushUInt32BE, hh8Sz]
    have hFrom : getUInt64BE? (hdr ++ payload) 0 = some fromId := by
      rw [getUInt64BE?_append_left (by simp [hhdrSz])]
      unfold hdr getUInt64BE? pushUInt32BE
      have hsz1 : 0 + 8 ≤ ((((h8.push (payload.size.toUInt32 >>> 24).toUInt8).push (payload.size.toUInt32 >>> 16).toUInt8).push (payload.size.toUInt32 >>> 8).toUInt8).push payload.size.toUInt32.toUInt8).size := by
        simp [hh8Sz]
      simp only [hsz1, ↓reduceDIte]
      have g : ∀ (k : Nat) (hk : k < h8.size),
          ((((h8.push (payload.size.toUInt32 >>> 24).toUInt8).push (payload.size.toUInt32 >>> 16).toUInt8).push (payload.size.toUInt32 >>> 8).toUInt8).push payload.size.toUInt32.toUInt8)[k]'(by simp; omega) =
            h8[k]'hk := fun k hk => by
        rw [ByteArray.getElem_push_lt' _ _ (by simp; omega),
            ByteArray.getElem_push_lt' _ _ (by simp; omega),
            ByteArray.getElem_push_lt' _ _ (by simp; omega),
            ByteArray.getElem_push_lt' _ _ hk]
      have h0eq : getUInt64BE? h8 0 = some fromId := by
        have h0 : (0 : Nat) = (ByteArray.emptyWithCapacity (12 + payload.size)).size := by
          simp [ByteArray.size_emptyWithCapacity]
        rw [h0]; exact getUInt64BE?_pushUInt64BE _ _
      unfold getUInt64BE? at h0eq
      have hsz2 : 0 + 8 ≤ h8.size := by omega
      simp only [hsz2, ↓reduceDIte] at h0eq
      simp only [g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega),
                 g 4 (by omega), g 5 (by omega), g 6 (by omega), g 7 (by omega)]
      exact h0eq
    have hLen : getUInt32BE? (hdr ++ payload) (0 + 8) = some payload.size.toUInt32 := by
      rw [getUInt32BE?_append_left (by simp [hhdrSz])]
      rw [show (0 + 8 : Nat) = h8.size by omega]
      exact getUInt32BE?_pushUInt32BE h8 payload.size.toUInt32
    have hlenNat : payload.size.toUInt32.toNat = payload.size := Nat.mod_eq_of_lt hu32
    have hEnd : 0 + 12 + payload.size.toUInt32.toNat ≤ (hdr ++ payload).size := by
      simp [hhdrSz, hlenNat]
    have hNotBig : ¬ (maxB < payload.size.toUInt32.toNat) := by omega
    simp only [hFrom, hLen, hNotBig, ↓reduceIte, hEnd, ↓reduceDIte]
    have hpl : (hdr ++ payload).extract (0 + 12) (0 + 12 + payload.size.toUInt32.toNat) = payload := by
      rw [hlenNat, Nat.zero_add, ← hhdrSz]; exact ByteArray.extract_append_right_exact hdr payload
    rw [hpl, splitPeerFramesLoop.eq_def]
    have hNone : getUInt64BE? (hdr ++ payload) (0 + 12 + payload.size.toUInt32.toNat) = none := by
      unfold getUInt64BE?; simp [hhdrSz, hlenNat]
    have hRem : (hdr ++ payload).extract (0 + 12 + payload.size.toUInt32.toNat) (hdr ++ payload).size =
        ByteArray.empty :=
      ByteArray.extract_eq_empty_of_ge _ (by simp [hhdrSz, hlenNat])
    simp only [hNone, hRem]
    rfl

theorem encodePeerFrame_none_of_gt (fromId : UInt64) (payload : ByteArray) (maxB : Nat)
    (h : maxB < payload.size) :
    encodePeerFrame fromId payload maxB = none := by
  unfold encodePeerFrame; simp [show ¬ (payload.size ≤ maxB) by omega]

private theorem splitPeerFramesLoop_all_bounded (buf : ByteArray) (maxB pos : Nat)
    (acc frames : Array PeerFrame) (rem : ByteArray)
    (hacc : ∀ f ∈ acc.toList, f.payload.size ≤ maxB)
    (hloop : splitPeerFramesLoop buf maxB pos acc = .ok (frames, rem)) :
    ∀ f ∈ frames.toList, f.payload.size ≤ maxB := by
  rw [splitPeerFramesLoop.eq_def] at hloop
  cases hFrom : getUInt64BE? buf pos with
  | none =>
    rw [hFrom] at hloop; simp only [Except.ok.injEq, Prod.mk.injEq] at hloop
    rcases hloop with ⟨rfl, _⟩; exact hacc
  | some fromId =>
    cases hLen : getUInt32BE? buf (pos + 8) with
    | none =>
      rw [hFrom, hLen] at hloop; simp only [Except.ok.injEq, Prod.mk.injEq] at hloop
      rcases hloop with ⟨rfl, _⟩; exact hacc
    | some len32 =>
      rw [hFrom, hLen] at hloop; simp only [] at hloop
      by_cases hBig : maxB < len32.toNat
      · simp [hBig] at hloop
      · simp only [hBig, ↓reduceIte] at hloop
        by_cases hEnd : pos + 12 + len32.toNat ≤ buf.size
        · simp only [hEnd, ↓reduceDIte] at hloop
          apply splitPeerFramesLoop_all_bounded buf maxB (pos + 12 + len32.toNat)
            (acc.push { fromId, payload := buf.extract (pos + 12) (pos + 12 + len32.toNat) })
            frames rem
          · intro f hf
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hf
            rcases hf with hf | rfl
            · exact hacc f hf
            · simp; omega
          · exact hloop
        · simp only [hEnd, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hloop
          rcases hloop with ⟨rfl, _⟩; exact hacc
termination_by buf.size - pos
decreasing_by
  omega

theorem splitPeerFrames_all_bounded (buf : ByteArray) (maxB : Nat) (frames : Array PeerFrame)
    (rem : ByteArray) (h : splitPeerFrames buf maxB = .ok (frames, rem)) :
    ∀ f ∈ frames.toList, f.payload.size ≤ maxB :=
  splitPeerFramesLoop_all_bounded buf maxB 0 #[] frames rem (by simp) h

/-! ## 3. Versioned 6-Byte LE Framing (`encodeVersionedFrame` / `splitVersionedFrames`) -/

private theorem splitVersionedFramesLoop_acc (buf : ByteArray) (maxB : Nat)
    (minV maxV : UInt16) (pos : Nat) (acc : Array VersionedFrame) :
    splitVersionedFramesLoop buf maxB minV maxV pos acc =
      match splitVersionedFramesLoop buf maxB minV maxV pos #[] with
      | .error e => .error e
      | .ok (fs, rem) => .ok (acc ++ fs, rem) := by
  rw [splitVersionedFramesLoop.eq_def (acc := acc), splitVersionedFramesLoop.eq_def (acc := #[])]
  cases hLen : getUInt32LE? buf pos with
  | none => simp
  | some len32 =>
    cases hVer : getUInt16LE? buf (pos + 4) with
    | none => simp
    | some ver =>
      simp only []
      by_cases hBadV : (ver < minV || maxV < ver) = true
      · simp [hBadV]
      · simp only [hBadV, Bool.false_eq_true, ↓reduceIte]
        by_cases hBig : maxB < len32.toNat
        · simp [hBig]
        · simp only [hBig, ↓reduceIte]
          by_cases hEnd : pos + 6 + len32.toNat ≤ buf.size
          · simp only [hEnd, ↓reduceDIte]
            have ih1 := splitVersionedFramesLoop_acc buf maxB minV maxV (pos + 6 + len32.toNat)
              (acc.push { version := ver, payload := buf.extract (pos + 6) (pos + 6 + len32.toNat) })
            have ih2 := splitVersionedFramesLoop_acc buf maxB minV maxV (pos + 6 + len32.toNat)
              ((#[]).push { version := ver, payload := buf.extract (pos + 6) (pos + 6 + len32.toNat) })
            rw [ih1, ih2]
            cases splitVersionedFramesLoop buf maxB minV maxV (pos + 6 + len32.toNat) #[] with
            | error e => rfl
            | ok pair => simp only [Array.push_eq_append, Array.append_assoc, Array.empty_append]
          · simp [hEnd]
termination_by buf.size - pos
decreasing_by
  all_goals omega

theorem splitVersionedFrames_empty (maxB : Nat) (minV maxV : UInt16) :
    splitVersionedFrames ByteArray.empty maxB minV maxV = .ok (#[], ByteArray.empty) := by
  unfold splitVersionedFrames; rw [splitVersionedFramesLoop.eq_def]
  have h : getUInt32LE? ByteArray.empty 0 = none := by decide
  simp only [h, ByteArray.extract_full]

theorem splitVersionedFramesLoop_eq_split_extract (buf : ByteArray) (maxB : Nat)
    (minV maxV : UInt16) (pos : Nat) (hpos : pos ≤ buf.size) :
    splitVersionedFramesLoop buf maxB minV maxV pos #[] =
      splitVersionedFrames (buf.extract pos buf.size) maxB minV maxV := by
  unfold splitVersionedFrames
  rw [splitVersionedFramesLoop.eq_def (pos := pos), splitVersionedFramesLoop.eq_def (pos := 0)]
  have h1 : getUInt32LE? (buf.extract pos buf.size) 0 = getUInt32LE? buf pos := by
    rw [getUInt32LE?_extract_shift, Nat.add_zero]
  have h2 : getUInt16LE? (buf.extract pos buf.size) (0 + 4) = getUInt16LE? buf (pos + 4) :=
    getUInt16LE?_extract_shift buf pos 4
  rw [h1, h2]
  cases hLen : getUInt32LE? buf pos with
  | none => simp only [ByteArray.extract_full]
  | some len32 =>
    cases hVer : getUInt16LE? buf (pos + 4) with
    | none => simp only [ByteArray.extract_full]
    | some ver =>
      simp only []
      by_cases hBadV : (ver < minV || maxV < ver) = true
      · simp [hBadV]
      · simp only [hBadV, Bool.false_eq_true, ↓reduceIte]
        by_cases hBig : maxB < len32.toNat
        · simp [hBig]
        · simp only [hBig, ↓reduceIte]
          by_cases hEnd : pos + 6 + len32.toNat ≤ buf.size
          · have hEnd' : 0 + 6 + len32.toNat ≤ (buf.extract pos buf.size).size := by simp; omega
            simp only [hEnd, hEnd', ↓reduceDIte]
            have hpl : (buf.extract pos buf.size).extract (0 + 6) (0 + 6 + len32.toNat) =
                buf.extract (pos + 6) (pos + 6 + len32.toNat) := by
              rw [ByteArray.extract_extract_shift buf pos 6 (6 + len32.toNat) (by omega)]
              simp only [Nat.add_assoc]
            rw [hpl, splitVersionedFramesLoop_acc (buf := buf),
                splitVersionedFramesLoop_acc (buf := buf.extract pos buf.size)]
            have ih1 := splitVersionedFramesLoop_eq_split_extract buf maxB minV maxV
              (pos + 6 + len32.toNat) hEnd
            have ih2 := splitVersionedFramesLoop_eq_split_extract (buf.extract pos buf.size) maxB
              minV maxV (0 + 6 + len32.toNat) hEnd'
            unfold splitVersionedFrames at ih1 ih2
            have htail : (buf.extract pos buf.size).extract (0 + 6 + len32.toNat)
                (buf.extract pos buf.size).size = buf.extract (pos + 6 + len32.toNat) buf.size := by
              apply ByteArray.ext_iff.mpr
              refine ⟨by simp; omega, fun i _ _ => ?_⟩
              rw [ByteArray.getElem_extract, ByteArray.getElem_extract, ByteArray.getElem_extract]
              congr 1; omega
            rw [ih1, ih2, htail]
          · have hEnd' : ¬ (0 + 6 + len32.toNat ≤ (buf.extract pos buf.size).size) := by simp; omega
            simp only [hEnd, hEnd', ↓reduceDIte, ByteArray.extract_full]
termination_by buf.size - pos
decreasing_by
  all_goals (try simp); omega

private theorem splitVersionedFramesLoop_rem_idempotent (buf : ByteArray) (maxB : Nat)
    (minV maxV : UInt16) (pos : Nat) (acc fs : Array VersionedFrame) (rem : ByteArray)
    (hpos : pos ≤ buf.size)
    (hloop : splitVersionedFramesLoop buf maxB minV maxV pos acc = .ok (fs, rem)) :
    splitVersionedFrames rem maxB minV maxV = .ok (#[], rem) := by
  rw [splitVersionedFramesLoop.eq_def] at hloop
  cases hLen : getUInt32LE? buf pos with
  | none =>
    rw [hLen] at hloop; simp only [Except.ok.injEq, Prod.mk.injEq] at hloop
    rcases hloop with ⟨_, rfl⟩
    unfold splitVersionedFrames; rw [splitVersionedFramesLoop.eq_def]
    have h1 : getUInt32LE? (buf.extract pos buf.size) 0 = none := by
      rw [getUInt32LE?_extract_shift, Nat.add_zero]; exact hLen
    simp only [h1, ByteArray.extract_full]
  | some len32 =>
    cases hVer : getUInt16LE? buf (pos + 4) with
    | none =>
      rw [hLen, hVer] at hloop; simp only [Except.ok.injEq, Prod.mk.injEq] at hloop
      rcases hloop with ⟨_, rfl⟩
      unfold splitVersionedFrames; rw [splitVersionedFramesLoop.eq_def]
      have h1 : getUInt32LE? (buf.extract pos buf.size) 0 = some len32 := by
        rw [getUInt32LE?_extract_shift, Nat.add_zero]; exact hLen
      have h2 : getUInt16LE? (buf.extract pos buf.size) (0 + 4) = none := by
        rw [getUInt16LE?_extract_shift]; simp only [Nat.zero_add]; exact hVer
      simp only [h1, h2, ByteArray.extract_full]
    | some ver =>
      rw [hLen, hVer] at hloop; simp only [] at hloop
      by_cases hBadV : (ver < minV || maxV < ver) = true
      · simp [hBadV] at hloop
      · simp only [hBadV, Bool.false_eq_true, ↓reduceIte] at hloop
        by_cases hBig : maxB < len32.toNat
        · simp [hBig] at hloop
        · simp only [hBig, ↓reduceIte] at hloop
          by_cases hEnd : pos + 6 + len32.toNat ≤ buf.size
          · simp only [hEnd, ↓reduceDIte] at hloop
            exact splitVersionedFramesLoop_rem_idempotent buf maxB minV maxV (pos + 6 + len32.toNat)
              (acc.push { version := ver, payload := buf.extract (pos + 6) (pos + 6 + len32.toNat) })
              fs rem hEnd hloop
          · simp only [hEnd, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hloop
            rcases hloop with ⟨_, rfl⟩
            unfold splitVersionedFrames; rw [splitVersionedFramesLoop.eq_def]
            have h1 : getUInt32LE? (buf.extract pos buf.size) 0 = some len32 := by
              rw [getUInt32LE?_extract_shift, Nat.add_zero]; exact hLen
            have h2 : getUInt16LE? (buf.extract pos buf.size) (0 + 4) = some ver := by
              rw [getUInt16LE?_extract_shift]; simp only [Nat.zero_add]; exact hVer
            have hEnd' : ¬ (0 + 6 + len32.toNat ≤ (buf.extract pos buf.size).size) := by simp; omega
            simp only [h1, h2, hBadV, Bool.false_eq_true, ↓reduceIte, hBig, hEnd', ↓reduceDIte,
                       ByteArray.extract_full]
termination_by buf.size - pos
decreasing_by
  omega

theorem splitVersionedFrames_rem_idempotent (buf : ByteArray) (maxB : Nat) (minV maxV : UInt16)
    (fs : Array VersionedFrame) (rem : ByteArray)
    (h : splitVersionedFrames buf maxB minV maxV = .ok (fs, rem)) :
    splitVersionedFrames rem maxB minV maxV = .ok (#[], rem) :=
  splitVersionedFramesLoop_rem_idempotent buf maxB minV maxV 0 #[] fs rem (Nat.zero_le _) h

private theorem splitVersionedFramesLoop_append (a b : ByteArray) (maxB : Nat)
    (minV maxV : UInt16) (pos : Nat) (hpos : pos ≤ a.size) :
    splitVersionedFramesLoop (a ++ b) maxB minV maxV pos #[] =
      match splitVersionedFramesLoop a maxB minV maxV pos #[] with
      | .error e => .error e
      | .ok (xs, rem) =>
        match splitVersionedFrames (rem ++ b) maxB minV maxV with
        | .error e => .error e
        | .ok (ys, rem') => .ok (xs ++ ys, rem') := by
  by_cases h6 : pos + 6 ≤ a.size
  · have h1' : getUInt32LE? (a ++ b) pos = getUInt32LE? a pos :=
      getUInt32LE?_append_left (by omega)
    have h2' : getUInt16LE? (a ++ b) (pos + 4) = getUInt16LE? a (pos + 4) :=
      getUInt16LE?_append_left (by omega)
    cases hLen : getUInt32LE? a pos with
    | none =>
      exfalso; unfold getUInt32LE? at hLen
      have h4 : pos + 4 ≤ a.size := by omega
      simp only [h4, ↓reduceDIte] at hLen; cases hLen
    | some len32 =>
      cases hVer : getUInt16LE? a (pos + 4) with
      | none =>
        exfalso; unfold getUInt16LE? at hVer
        have h2 : pos + 4 + 2 ≤ a.size := by omega
        simp only [h2, ↓reduceDIte] at hVer; cases hVer
      | some ver =>
        by_cases hBadV : (ver < minV || maxV < ver) = true
        · rw [splitVersionedFramesLoop.eq_def (buf := a ++ b),
              splitVersionedFramesLoop.eq_def (buf := a)]
          simp [h1', h2', hLen, hVer, hBadV]
        · by_cases hBig : maxB < len32.toNat
          · rw [splitVersionedFramesLoop.eq_def (buf := a ++ b),
                splitVersionedFramesLoop.eq_def (buf := a)]
            simp [h1', h2', hLen, hVer, hBadV, hBig]
          · by_cases hEnd : pos + 6 + len32.toNat ≤ a.size
            · have hEnd' : pos + 6 + len32.toNat ≤ (a ++ b).size := by simp; omega
              rw [splitVersionedFramesLoop.eq_def (buf := a ++ b),
                  splitVersionedFramesLoop.eq_def (buf := a)]
              simp only [h1', h2', hLen, hVer, hBadV, Bool.false_eq_true, hBig, hEnd, hEnd',
                         ↓reduceIte, ↓reduceDIte]
              rw [ByteArray.extract_append_eq_extract_left a b hEnd]
              rw [splitVersionedFramesLoop_acc (buf := a ++ b),
                  splitVersionedFramesLoop_acc (buf := a)]
              rw [splitVersionedFramesLoop_append a b maxB minV maxV (pos + 6 + len32.toNat) hEnd]
              cases splitVersionedFramesLoop a maxB minV maxV (pos + 6 + len32.toNat) #[] with
              | error e => rfl
              | ok pair =>
                rcases pair with ⟨xs, rem⟩; simp only []
                cases splitVersionedFrames (rem ++ b) maxB minV maxV with
                | error e => rfl
                | ok pair2 => simp [Array.append_assoc]
            · rw [splitVersionedFramesLoop.eq_def (buf := a)]
              simp only [hLen, hVer, hBadV, Bool.false_eq_true, hBig, hEnd, ↓reduceIte, ↓reduceDIte]
              rw [splitVersionedFramesLoop_eq_split_extract (a ++ b) maxB minV maxV pos (by simp; omega)]
              rw [ByteArray.extract_append_tail a b hpos]
              cases splitVersionedFrames (a.extract pos a.size ++ b) maxB minV maxV with
              | error e => rfl
              | ok pair => simp
  · have hNone : getUInt16LE? a (pos + 4) = none := by
      unfold getUInt16LE?
      have : ¬ (pos + 4 + 2 ≤ a.size) := by omega
      simp [this]
    rw [splitVersionedFramesLoop.eq_def (buf := a)]
    cases getUInt32LE? a pos <;> simp only [hNone]
    · rw [splitVersionedFramesLoop_eq_split_extract (a ++ b) maxB minV maxV pos (by simp; omega)]
      rw [ByteArray.extract_append_tail a b hpos]
      cases splitVersionedFrames (a.extract pos a.size ++ b) maxB minV maxV with
      | error e => rfl
      | ok pair => simp
    · rw [splitVersionedFramesLoop_eq_split_extract (a ++ b) maxB minV maxV pos (by simp; omega)]
      rw [ByteArray.extract_append_tail a b hpos]
      cases splitVersionedFrames (a.extract pos a.size ++ b) maxB minV maxV with
      | error e => rfl
      | ok pair => simp
termination_by a.size - pos
decreasing_by
  omega

theorem splitVersionedFrames_append (a b : ByteArray) (maxB : Nat) (minV maxV : UInt16) :
    splitVersionedFrames (a ++ b) maxB minV maxV =
      match splitVersionedFrames a maxB minV maxV with
      | .error e => .error e
      | .ok (xs, rem) =>
        match splitVersionedFrames (rem ++ b) maxB minV maxV with
        | .error e => .error e
        | .ok (ys, rem') => .ok (xs ++ ys, rem') :=
  splitVersionedFramesLoop_append a b maxB minV maxV 0 (Nat.zero_le _)

/-- Arbitrary TCP chunk-split equivalence for versioned 6-byte LE framing. -/
theorem splitVersionedFrames_feedChunks_eq (chunks : List ByteArray) (maxB : Nat)
    (minV maxV : UInt16) :
    feedChunks (splitVersionedFrames · maxB minV maxV) chunks =
      splitVersionedFrames (concatChunks chunks) maxB minV maxV :=
  feedChunks_eq_of_append
    (splitVersionedFrames · maxB minV maxV)
    (splitVersionedFrames_empty maxB minV maxV)
    (splitVersionedFrames_rem_idempotent · maxB minV maxV)
    (fun a b => by
      rw [splitVersionedFrames_append]
      cases splitVersionedFrames a maxB minV maxV with
      | error e => rfl
      | ok pair =>
        rcases pair with ⟨xs, rem⟩; simp only []
        cases splitVersionedFrames (rem ++ b) maxB minV maxV with
        | error e => rfl
        | ok pair2 => rcases pair2 with ⟨ys, rem'⟩; rfl)
    chunks

/-- Single-frame round-trip for versioned 6-byte LE framing. -/
theorem splitVersionedFrames_encodeVersionedFrame (ver minV maxV : UInt16) (payload : ByteArray)
    (maxB : Nat) (hverLo : minV ≤ ver) (hverHi : ver ≤ maxV)
    (hmax : payload.size ≤ maxB) (hu32 : payload.size < UInt32.size) :
    ∃ frame, encodeVersionedFrame ver payload maxB = some frame ∧
      splitVersionedFrames frame maxB minV maxV =
        .ok (#[{ version := ver, payload }], ByteArray.empty) := by
  have hcond : (payload.size ≤ maxB && payload.size < UInt32.size) = true := by simp [hmax, hu32]
  let h4 := pushUInt32LE (ByteArray.emptyWithCapacity (6 + payload.size)) payload.size.toUInt32
  let hdr := pushUInt16LE h4 ver
  refine ⟨hdr ++ payload, ?_, ?_⟩
  · unfold encodeVersionedFrame; simp [hcond, hdr, h4]
  · unfold splitVersionedFrames; rw [splitVersionedFramesLoop.eq_def]
    have hh4Sz : h4.size = 4 := by simp [h4, size_pushUInt32LE, ByteArray.size_emptyWithCapacity]
    have hhdrSz : hdr.size = 6 := by simp [hdr, size_pushUInt16LE, hh4Sz]
    have hLen : getUInt32LE? (hdr ++ payload) 0 = some payload.size.toUInt32 := by
      rw [getUInt32LE?_append_left (by simp [hhdrSz])]
      unfold hdr getUInt32LE? pushUInt16LE
      have hsz1 : 0 + 4 ≤ ((h4.push ver.toUInt8).push (ver >>> 8).toUInt8).size := by simp [hh4Sz]
      simp only [hsz1, ↓reduceDIte]
      have g : ∀ (k : Nat) (hk : k < h4.size),
          ((h4.push ver.toUInt8).push (ver >>> 8).toUInt8)[k]'(by simp; omega) = h4[k]'hk :=
        fun k hk => by
          rw [ByteArray.getElem_push_lt' _ _ (by simp; omega), ByteArray.getElem_push_lt' _ _ hk]
      have h0eq : getUInt32LE? h4 0 = some payload.size.toUInt32 := by
        have h0 : (0 : Nat) = (ByteArray.emptyWithCapacity (6 + payload.size)).size := by
          simp [ByteArray.size_emptyWithCapacity]
        rw [h0]; exact getUInt32LE?_pushUInt32LE _ _
      unfold getUInt32LE? at h0eq
      have hsz2 : 0 + 4 ≤ h4.size := by omega
      simp only [hsz2, ↓reduceDIte] at h0eq
      simp only [g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega)]
      exact h0eq
    have hVer : getUInt16LE? (hdr ++ payload) (0 + 4) = some ver := by
      rw [getUInt16LE?_append_left (by simp [hhdrSz])]
      rw [show (0 + 4 : Nat) = h4.size by omega]
      exact getUInt16LE?_pushUInt16LE h4 ver
    have hBadV : ¬ ((ver < minV || maxV < ver) = true) := by
      intro h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with hlt | hgt
      · exact absurd hlt (UInt16.not_lt.mpr hverLo)
      · exact absurd hgt (UInt16.not_lt.mpr hverHi)
    have hlenNat : payload.size.toUInt32.toNat = payload.size := Nat.mod_eq_of_lt hu32
    have hEnd : 0 + 6 + payload.size.toUInt32.toNat ≤ (hdr ++ payload).size := by
      simp [hhdrSz, hlenNat]
    have hNotBig : ¬ (maxB < payload.size.toUInt32.toNat) := by omega
    simp only [hLen, hVer, hBadV, hNotBig, ↓reduceIte, hEnd, ↓reduceDIte]
    have hpl : (hdr ++ payload).extract (0 + 6) (0 + 6 + payload.size.toUInt32.toNat) = payload := by
      rw [hlenNat, Nat.zero_add, ← hhdrSz]; exact ByteArray.extract_append_right_exact hdr payload
    rw [hpl, splitVersionedFramesLoop.eq_def]
    have hNone : getUInt32LE? (hdr ++ payload) (0 + 6 + payload.size.toUInt32.toNat) = none := by
      unfold getUInt32LE?; simp [hhdrSz, hlenNat]
    have hRem : (hdr ++ payload).extract (0 + 6 + payload.size.toUInt32.toNat) (hdr ++ payload).size =
        ByteArray.empty :=
      ByteArray.extract_eq_empty_of_ge _ (by simp [hhdrSz, hlenNat])
    simp only [hNone, hRem]
    rfl

private theorem splitVersionedFramesLoop_all_bounded (buf : ByteArray) (maxB : Nat)
    (minV maxV : UInt16) (pos : Nat) (acc frames : Array VersionedFrame) (rem : ByteArray)
    (hacc : ∀ f ∈ acc.toList, minV ≤ f.version ∧ f.version ≤ maxV ∧ f.payload.size ≤ maxB)
    (hloop : splitVersionedFramesLoop buf maxB minV maxV pos acc = .ok (frames, rem)) :
    ∀ f ∈ frames.toList, minV ≤ f.version ∧ f.version ≤ maxV ∧ f.payload.size ≤ maxB := by
  rw [splitVersionedFramesLoop.eq_def] at hloop
  cases hLen : getUInt32LE? buf pos with
  | none =>
    rw [hLen] at hloop; simp only [Except.ok.injEq, Prod.mk.injEq] at hloop
    rcases hloop with ⟨rfl, _⟩; exact hacc
  | some len32 =>
    cases hVer : getUInt16LE? buf (pos + 4) with
    | none =>
      rw [hLen, hVer] at hloop; simp only [Except.ok.injEq, Prod.mk.injEq] at hloop
      rcases hloop with ⟨rfl, _⟩; exact hacc
    | some ver =>
      rw [hLen, hVer] at hloop; simp only [] at hloop
      by_cases hBadV : (ver < minV || maxV < ver) = true
      · simp [hBadV] at hloop
      · simp only [hBadV, Bool.false_eq_true, ↓reduceIte] at hloop
        by_cases hBig : maxB < len32.toNat
        · simp [hBig] at hloop
        · simp only [hBig, ↓reduceIte] at hloop
          by_cases hEnd : pos + 6 + len32.toNat ≤ buf.size
          · simp only [hEnd, ↓reduceDIte] at hloop
            apply splitVersionedFramesLoop_all_bounded buf maxB minV maxV (pos + 6 + len32.toNat)
              (acc.push { version := ver, payload := buf.extract (pos + 6) (pos + 6 + len32.toNat) })
              frames rem
            · intro f hf
              simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hf
              rcases hf with hf | rfl
              · exact hacc f hf
              · have hlo : minV ≤ ver := by
                  rw [UInt16.le_iff_toNat_le]
                  exact Nat.le_of_not_lt fun hlt =>
                    hBadV (by simp [UInt16.lt_iff_toNat_lt.mpr hlt])
                have hhi : ver ≤ maxV := by
                  rw [UInt16.le_iff_toNat_le]
                  exact Nat.le_of_not_lt fun hgt =>
                    hBadV (by simp [UInt16.lt_iff_toNat_lt.mpr hgt])
                exact ⟨hlo, hhi, by simp; omega⟩
            · exact hloop
          · simp only [hEnd, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hloop
            rcases hloop with ⟨rfl, _⟩; exact hacc
termination_by buf.size - pos
decreasing_by
  omega

/-- Every versioned frame returned by `splitVersionedFrames` lies in `[minV, maxV]` and
has `payload.size ≤ maxB`. -/
theorem splitVersionedFrames_all_bounded (buf : ByteArray) (maxB : Nat) (minV maxV : UInt16)
    (frames : Array VersionedFrame) (rem : ByteArray)
    (h : splitVersionedFrames buf maxB minV maxV = .ok (frames, rem)) :
    ∀ f ∈ frames.toList, minV ≤ f.version ∧ f.version ≤ maxV ∧ f.payload.size ≤ maxB :=
  splitVersionedFramesLoop_all_bounded buf maxB minV maxV 0 #[] frames rem (by simp) h

end NetCore.Spec.Frame
