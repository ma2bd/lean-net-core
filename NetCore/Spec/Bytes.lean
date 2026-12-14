import NetCore.Wire

/-!
# Pure `ByteArray` & Endian Round-Trip Lemmas (`NetCore/Spec/Bytes.lean`)

Zero `IO`, zero FFI, zero Mathlib.
Provides foundational `ByteArray` algebra (`append`, `extract`, `push`, indexing)
and exact big-endian / little-endian round-trip proofs used by `GrpcProofs` and `FrameProofs`.
-/

namespace NetCore.Spec

open NetCore.Wire

/-! ## `ByteArray` Helper Lemmas -/

theorem ByteArray.ext_data {a b : ByteArray} (h : a.data = b.data) : a = b := by
  cases a; cases b; cases h; rfl

theorem ByteArray.ext_iff {a b : ByteArray} :
    a = b ↔ a.size = b.size ∧ ∀ (i : Nat) (h1 : i < a.size) (h2 : i < b.size), a[i]'h1 = b[i]'h2 := by
  constructor
  · intro h; subst h; exact ⟨rfl, fun _ _ _ => rfl⟩
  · intro ⟨hsz, hget⟩
    apply ByteArray.ext_data
    apply Array.ext
    · exact hsz
    · intro i h1 h2
      exact hget i h1 h2

theorem ByteArray.size_emptyWithCapacity (c : Nat) : (ByteArray.emptyWithCapacity c).size = 0 :=
  rfl

theorem ByteArray.emptyWithCapacity_eq_empty (c : Nat) :
    ByteArray.emptyWithCapacity c = ByteArray.empty := by
  apply ByteArray.ext_iff.mpr
  refine ⟨by simp [ByteArray.size_emptyWithCapacity], fun i h1 _ => ?_⟩
  simp [ByteArray.size_emptyWithCapacity] at h1

theorem ByteArray.append_empty_left (b : ByteArray) : ByteArray.empty ++ b = b := by
  apply ByteArray.ext_iff.mpr
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  simp

theorem ByteArray.append_empty_right (b : ByteArray) : b ++ ByteArray.empty = b := by
  apply ByteArray.ext_iff.mpr
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  rw [ByteArray.getElem_append_left (by omega)]

theorem ByteArray.append_assoc' (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ByteArray.ext_iff.mpr
  refine ⟨by simp; omega, fun i h1 h2 => ?_⟩
  by_cases hi : i < a.size
  · rw [ByteArray.getElem_append_left (by simp; omega),
        ByteArray.getElem_append_left hi,
        ByteArray.getElem_append_left hi]
  · by_cases hi2 : i < a.size + b.size
    · rw [ByteArray.getElem_append_left (by simp; omega),
          ByteArray.getElem_append_right (by omega),
          ByteArray.getElem_append_right (by omega),
          ByteArray.getElem_append_left (by omega)]
    · rw [ByteArray.getElem_append_right (by simp; omega),
          ByteArray.getElem_append_right (by omega),
          ByteArray.getElem_append_right (by omega)]
      congr 1
      simp
      omega

theorem ByteArray.extract_eq_empty_of_ge (b : ByteArray) {start : Nat} (h : b.size ≤ start) :
    b.extract start b.size = ByteArray.empty := by
  apply ByteArray.ext_iff.mpr
  refine ⟨by simp; omega, fun i h1 _ => ?_⟩
  simp at h1
  omega

theorem ByteArray.extract_full (b : ByteArray) : b.extract 0 b.size = b := by
  apply ByteArray.ext_iff.mpr
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  simp

theorem ByteArray.extract_append_left_exact (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  apply ByteArray.ext_iff.mpr
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  rw [ByteArray.getElem_extract]
  simp only [Nat.zero_add]
  rw [ByteArray.getElem_append_left h2]

theorem ByteArray.extract_append_right_exact (a b : ByteArray) :
    (a ++ b).extract a.size (a.size + b.size) = b := by
  apply ByteArray.ext_iff.mpr
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  rw [ByteArray.getElem_extract]
  rw [ByteArray.getElem_append_right (by omega)]
  congr 1
  omega

theorem ByteArray.extract_extract_shift (b : ByteArray) (pos a c : Nat)
    (h1 : pos + c ≤ b.size) :
    (b.extract pos b.size).extract a c = b.extract (pos + a) (pos + c) := by
  apply ByteArray.ext_iff.mpr
  refine ⟨by simp; omega, fun i hi1 hi2 => ?_⟩
  rw [ByteArray.getElem_extract, ByteArray.getElem_extract, ByteArray.getElem_extract]
  congr 1
  omega

theorem ByteArray.extract_append_eq_extract_left (a b : ByteArray) {start stop : Nat}
    (h : stop ≤ a.size) :
    (a ++ b).extract start stop = a.extract start stop := by
  apply ByteArray.ext_iff.mpr
  refine ⟨by simp; omega, fun i h1 h2 => ?_⟩
  rw [ByteArray.getElem_extract, ByteArray.getElem_extract]
  rw [ByteArray.getElem_append_left (by simp at h2; omega)]

theorem ByteArray.extract_append_tail (a b : ByteArray) {pos : Nat} (h : pos ≤ a.size) :
    (a ++ b).extract pos (a ++ b).size = a.extract pos a.size ++ b := by
  apply ByteArray.ext_iff.mpr
  refine ⟨by simp; omega, fun i h1 h2 => ?_⟩
  rw [ByteArray.getElem_extract]
  have hsz : (a.extract pos a.size).size = a.size - pos := by simp
  by_cases hi : i < (a.extract pos a.size).size
  · rw [ByteArray.getElem_append_left hi, ByteArray.getElem_extract]
    rw [ByteArray.getElem_append_left (by omega)]
  · rw [ByteArray.getElem_append_right (by omega)]
    rw [ByteArray.getElem_append_right (by omega)]
    congr 1
    omega

theorem ByteArray.getElem_push_lt' (b : ByteArray) (v : UInt8) {i : Nat} (hi : i < b.size) :
    (b.push v)[i]'(by simp; omega) = b[i]'hi :=
  Array.getElem_push_lt hi

theorem ByteArray.getElem_push_eq' (b : ByteArray) (v : UInt8) :
    (b.push v)[b.size]'(by simp) = v :=
  Array.getElem_push_eq

theorem concatChunks_cons (c : ByteArray) (cs : List ByteArray) :
    concatChunks (c :: cs) = c ++ concatChunks cs := by
  unfold concatChunks
  simp only [List.foldl_cons, ByteArray.append_empty_left]
  suffices ∀ (acc : ByteArray) (xs : List ByteArray),
      xs.foldl (· ++ ·) acc = acc ++ xs.foldl (· ++ ·) ByteArray.empty by
    exact this c cs
  intro acc xs
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ByteArray.append_empty_left]
    rw [ih (acc ++ x), ih x, ByteArray.append_assoc']

theorem concatChunks_nil : concatChunks [] = ByteArray.empty := rfl

/-- Generic arbitrary TCP chunk-split equivalence theorem:
for any pure frame splitter satisfying empty-base, remainder idempotence, and
concatenation composition, feeding ANY list of chunks incrementally via `feedChunks`
produces the exact same frames, trailing remainder, or error as calling `split` once
on `concatChunks chunks`. -/
theorem feedChunks_eq_of_append {α ε : Type}
    (split : ByteArray → Except ε (Array α × ByteArray))
    (hEmpty : split ByteArray.empty = .ok (#[], ByteArray.empty))
    (hRem : ∀ b fs rem, split b = .ok (fs, rem) → split rem = .ok (#[], rem))
    (hAppend : ∀ a b, split (a ++ b) =
      match split a with
      | .error e => .error e
      | .ok (xs, rem) =>
        match split (rem ++ b) with
        | .error e => .error e
        | .ok (ys, rem') => .ok (xs ++ ys, rem'))
    (chunks : List ByteArray) :
    feedChunks split chunks = split (concatChunks chunks) := by
  unfold feedChunks
  suffices ∀ (cs : List ByteArray) (acc : Array α) (rem : ByteArray),
      split rem = .ok (#[], rem) →
      feedChunks.go split cs acc rem =
        match split (rem ++ concatChunks cs) with
        | .error e => .error e
        | .ok (fs, rem') => .ok (acc ++ fs, rem') by
    have h := this chunks #[] ByteArray.empty hEmpty
    rw [ByteArray.append_empty_left] at h
    rw [h]
    cases split (concatChunks chunks) with
    | error e => rfl
    | ok pair => simp
  intro cs
  induction cs with
  | nil =>
    intro acc rem hrem
    simp [feedChunks.go, concatChunks_nil, hrem]
  | cons c cs ih =>
    intro acc rem _
    simp only [feedChunks.go, concatChunks_cons]
    rw [← ByteArray.append_assoc', hAppend (rem ++ c) (concatChunks cs)]
    cases h1 : split (rem ++ c) with
    | error e => rfl
    | ok pair =>
      rcases pair with ⟨frames, rem'⟩
      simp only []
      have hrem' := hRem (rem ++ c) frames rem' h1
      rw [ih (acc ++ frames) rem' hrem']
      cases split (rem' ++ concatChunks cs) with
      | error e => rfl
      | ok pair2 => simp [Array.append_assoc]

/-! ## Bitwise Endian Reassembly Lemmas (Pure Kernel Proofs, Zero `ofReduceBool`) -/

private theorem bitvec_slice_getLsbD {w : Nat} (x : BitVec w) (k : Nat) (i : Nat) (hi : i < w) :
    (((x >>> k).setWidth 8).setWidth w <<< k).getLsbD i =
      (decide (k ≤ i ∧ i < k + 8) && x.getLsbD i) := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi,
             decide_true, Bool.true_and]
  by_cases hk : k ≤ i
  · have hnot : ¬ (i < k) := by omega
    have hadd : k + (i - k) = i := by omega
    by_cases hlt : i < k + 8
    · have hsub : i - k < 8 := by omega
      have hltw : i - k < w := by omega
      simp [hnot, hlt, hk, hsub, hltw, hadd]
    · have hsub : ¬ (i - k < 8) := by omega
      simp [hnot, hlt, hsub]
  · have hlt : i < k := by omega
    simp [hk, hlt]

private theorem u16_low_getLsbD (v : UInt16) (i : Nat) (hi : i < 16) :
    v.toUInt8.toUInt16.toBitVec.getLsbD i = (decide (i < 8) && v.toBitVec.getLsbD i) := by
  simp only [UInt8.toBitVec_toUInt16, UInt16.toBitVec_toUInt8, BitVec.getLsbD_setWidth, hi,
             decide_true, Bool.true_and]

private theorem u16_slice_getLsbD (v : UInt16) (k : UInt16) (hk : k.toNat < 16) (i : Nat) (hi : i < 16) :
    ((v >>> k).toUInt8.toUInt16 <<< k).toBitVec.getLsbD i =
      (decide (k.toNat ≤ i ∧ i < k.toNat + 8) && v.toBitVec.getLsbD i) := by
  have hmod : (k.toBitVec % 16).toNat = k.toNat := by
    change k.toNat % 16 = k.toNat; exact Nat.mod_eq_of_lt hk
  simp only [UInt16.toBitVec_shiftLeft, UInt16.toBitVec_shiftRight,
             UInt8.toBitVec_toUInt16, UInt16.toBitVec_toUInt8,
             BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', hmod]
  exact bitvec_slice_getLsbD v.toBitVec k.toNat i hi

private theorem u32_low_getLsbD (v : UInt32) (i : Nat) (hi : i < 32) :
    v.toUInt8.toUInt32.toBitVec.getLsbD i = (decide (i < 8) && v.toBitVec.getLsbD i) := by
  simp only [UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8, BitVec.getLsbD_setWidth, hi,
             decide_true, Bool.true_and]

private theorem u32_slice_getLsbD (v : UInt32) (k : UInt32) (hk : k.toNat < 32) (i : Nat) (hi : i < 32) :
    ((v >>> k).toUInt8.toUInt32 <<< k).toBitVec.getLsbD i =
      (decide (k.toNat ≤ i ∧ i < k.toNat + 8) && v.toBitVec.getLsbD i) := by
  have hmod : (k.toBitVec % 32).toNat = k.toNat := by
    change k.toNat % 32 = k.toNat; exact Nat.mod_eq_of_lt hk
  simp only [UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
             UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8,
             BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', hmod]
  exact bitvec_slice_getLsbD v.toBitVec k.toNat i hi

private theorem u64_low_getLsbD (v : UInt64) (i : Nat) (hi : i < 64) :
    v.toUInt8.toUInt64.toBitVec.getLsbD i = (decide (i < 8) && v.toBitVec.getLsbD i) := by
  simp only [UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, hi,
             decide_true, Bool.true_and]

private theorem u64_slice_getLsbD (v : UInt64) (k : UInt64) (hk : k.toNat < 64) (i : Nat) (hi : i < 64) :
    ((v >>> k).toUInt8.toUInt64 <<< k).toBitVec.getLsbD i =
      (decide (k.toNat ≤ i ∧ i < k.toNat + 8) && v.toBitVec.getLsbD i) := by
  have hmod : (k.toBitVec % 64).toNat = k.toNat := by
    change k.toNat % 64 = k.toNat; exact Nat.mod_eq_of_lt hk
  simp only [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
             UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8,
             BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', hmod]
  exact bitvec_slice_getLsbD v.toBitVec k.toNat i hi

theorem uint16_be_reassemble (v : UInt16) :
    (((v >>> 8).toUInt8.toUInt16 <<< 8) ||| v.toUInt8.toUInt16) = v := by
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [UInt16.toBitVec_or, BitVec.getLsbD_or,
      u16_slice_getLsbD v 8 (by decide) i hi, u16_low_getLsbD v i hi]
  by_cases h : i < 8 <;> simp [h, show (8 : UInt16).toNat = 8 by decide]
  have : 8 ≤ i ∧ i < 16 := by omega
  simp [this]

theorem uint32_be_reassemble (v : UInt32) :
    (((v >>> 24).toUInt8.toUInt32 <<< 24) |||
     ((v >>> 16).toUInt8.toUInt32 <<< 16) |||
     ((v >>> 8).toUInt8.toUInt32 <<< 8) |||
     v.toUInt8.toUInt32) = v := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or,
             u32_slice_getLsbD v 24 (by decide) i hi,
             u32_slice_getLsbD v 16 (by decide) i hi,
             u32_slice_getLsbD v 8 (by decide) i hi,
             u32_low_getLsbD v i hi,
             show (24 : UInt32).toNat = 24 by decide,
             show (16 : UInt32).toNat = 16 by decide,
             show (8 : UInt32).toNat = 8 by decide]
  have hcase : (i < 8) ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hcase with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    cases hv : v.toBitVec.getLsbD i <;> simp_all <;> omega

theorem uint64_be_reassemble (v : UInt64) :
    (((v >>> 56).toUInt8.toUInt64 <<< 56) |||
     ((v >>> 48).toUInt8.toUInt64 <<< 48) |||
     ((v >>> 40).toUInt8.toUInt64 <<< 40) |||
     ((v >>> 32).toUInt8.toUInt64 <<< 32) |||
     ((v >>> 24).toUInt8.toUInt64 <<< 24) |||
     ((v >>> 16).toUInt8.toUInt64 <<< 16) |||
     ((v >>> 8).toUInt8.toUInt64 <<< 8) |||
     v.toUInt8.toUInt64) = v := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or,
             u64_slice_getLsbD v 56 (by decide) i hi,
             u64_slice_getLsbD v 48 (by decide) i hi,
             u64_slice_getLsbD v 40 (by decide) i hi,
             u64_slice_getLsbD v 32 (by decide) i hi,
             u64_slice_getLsbD v 24 (by decide) i hi,
             u64_slice_getLsbD v 16 (by decide) i hi,
             u64_slice_getLsbD v 8 (by decide) i hi,
             u64_low_getLsbD v i hi,
             show (56 : UInt64).toNat = 56 by decide,
             show (48 : UInt64).toNat = 48 by decide,
             show (40 : UInt64).toNat = 40 by decide,
             show (32 : UInt64).toNat = 32 by decide,
             show (24 : UInt64).toNat = 24 by decide,
             show (16 : UInt64).toNat = 16 by decide,
             show (8 : UInt64).toNat = 8 by decide]
  have hcase :
      (i < 8) ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hcase with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    cases hv : v.toBitVec.getLsbD i <;> simp_all <;> omega

theorem uint16_le_reassemble (v : UInt16) :
    (v.toUInt8.toUInt16 ||| ((v >>> 8).toUInt8.toUInt16 <<< 8)) = v := by
  rw [UInt16.or_comm]; exact uint16_be_reassemble v

theorem uint32_le_reassemble (v : UInt32) :
    (v.toUInt8.toUInt32 |||
     ((v >>> 8).toUInt8.toUInt32 <<< 8) |||
     ((v >>> 16).toUInt8.toUInt32 <<< 16) |||
     ((v >>> 24).toUInt8.toUInt32 <<< 24)) = v := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or,
             u32_slice_getLsbD v 24 (by decide) i hi,
             u32_slice_getLsbD v 16 (by decide) i hi,
             u32_slice_getLsbD v 8 (by decide) i hi,
             u32_low_getLsbD v i hi,
             show (24 : UInt32).toNat = 24 by decide,
             show (16 : UInt32).toNat = 16 by decide,
             show (8 : UInt32).toNat = 8 by decide]
  have hcase : (i < 8) ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hcase with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    cases hv : v.toBitVec.getLsbD i <;> simp_all <;> omega

/-! ## `pushUInt*` / `getUInt*?` Exact Round-Trips & Extension Stability -/

theorem size_pushUInt16BE (b : ByteArray) (v : UInt16) : (pushUInt16BE b v).size = b.size + 2 := by
  simp [pushUInt16BE]

theorem size_pushUInt32BE (b : ByteArray) (v : UInt32) : (pushUInt32BE b v).size = b.size + 4 := by
  simp [pushUInt32BE]

theorem size_pushUInt64BE (b : ByteArray) (v : UInt64) : (pushUInt64BE b v).size = b.size + 8 := by
  simp [pushUInt64BE]

theorem size_pushUInt16LE (b : ByteArray) (v : UInt16) : (pushUInt16LE b v).size = b.size + 2 := by
  simp [pushUInt16LE]

theorem size_pushUInt32LE (b : ByteArray) (v : UInt32) : (pushUInt32LE b v).size = b.size + 4 := by
  simp [pushUInt32LE]

theorem size_pushUInt64LE (b : ByteArray) (v : UInt64) : (pushUInt64LE b v).size = b.size + 8 := by
  simp [pushUInt64LE]

theorem getUInt16BE?_append_left {a b : ByteArray} {pos : Nat} (h : pos + 2 ≤ a.size) :
    getUInt16BE? (a ++ b) pos = getUInt16BE? a pos := by
  unfold getUInt16BE?
  have h2 : pos + 2 ≤ (a ++ b).size := by simp; omega
  simp only [h2, h, ↓reduceDIte,
             ByteArray.getElem_append_left (by omega : pos < a.size),
             ByteArray.getElem_append_left (by omega : pos + 1 < a.size)]

theorem getUInt32BE?_append_left {a b : ByteArray} {pos : Nat} (h : pos + 4 ≤ a.size) :
    getUInt32BE? (a ++ b) pos = getUInt32BE? a pos := by
  unfold getUInt32BE?
  have h2 : pos + 4 ≤ (a ++ b).size := by simp; omega
  simp only [h2, h, ↓reduceDIte,
             ByteArray.getElem_append_left (by omega : pos < a.size),
             ByteArray.getElem_append_left (by omega : pos + 1 < a.size),
             ByteArray.getElem_append_left (by omega : pos + 2 < a.size),
             ByteArray.getElem_append_left (by omega : pos + 3 < a.size)]

theorem getUInt64BE?_append_left {a b : ByteArray} {pos : Nat} (h : pos + 8 ≤ a.size) :
    getUInt64BE? (a ++ b) pos = getUInt64BE? a pos := by
  unfold getUInt64BE?
  have h2 : pos + 8 ≤ (a ++ b).size := by simp; omega
  simp only [h2, h, ↓reduceDIte,
             ByteArray.getElem_append_left (by omega : pos < a.size),
             ByteArray.getElem_append_left (by omega : pos + 1 < a.size),
             ByteArray.getElem_append_left (by omega : pos + 2 < a.size),
             ByteArray.getElem_append_left (by omega : pos + 3 < a.size),
             ByteArray.getElem_append_left (by omega : pos + 4 < a.size),
             ByteArray.getElem_append_left (by omega : pos + 5 < a.size),
             ByteArray.getElem_append_left (by omega : pos + 6 < a.size),
             ByteArray.getElem_append_left (by omega : pos + 7 < a.size)]

theorem getUInt16LE?_append_left {a b : ByteArray} {pos : Nat} (h : pos + 2 ≤ a.size) :
    getUInt16LE? (a ++ b) pos = getUInt16LE? a pos := by
  unfold getUInt16LE?
  have h2 : pos + 2 ≤ (a ++ b).size := by simp; omega
  simp only [h2, h, ↓reduceDIte,
             ByteArray.getElem_append_left (by omega : pos < a.size),
             ByteArray.getElem_append_left (by omega : pos + 1 < a.size)]

theorem getUInt32LE?_append_left {a b : ByteArray} {pos : Nat} (h : pos + 4 ≤ a.size) :
    getUInt32LE? (a ++ b) pos = getUInt32LE? a pos := by
  unfold getUInt32LE?
  have h2 : pos + 4 ≤ (a ++ b).size := by simp; omega
  simp only [h2, h, ↓reduceDIte,
             ByteArray.getElem_append_left (by omega : pos < a.size),
             ByteArray.getElem_append_left (by omega : pos + 1 < a.size),
             ByteArray.getElem_append_left (by omega : pos + 2 < a.size),
             ByteArray.getElem_append_left (by omega : pos + 3 < a.size)]

theorem getUInt16BE?_extract_shift (b : ByteArray) (pos off : Nat) :
    getUInt16BE? (b.extract pos b.size) off = getUInt16BE? b (pos + off) := by
  unfold getUInt16BE?
  by_cases h : pos + off + 2 ≤ b.size
  · have h1 : off + 2 ≤ (b.extract pos b.size).size := by simp; omega
    simp only [h1, h, ↓reduceDIte, ByteArray.getElem_extract]
    have e1 : pos + (off + 1) = pos + off + 1 := by omega
    simp only [e1]
  · have h1 : ¬ (off + 2 ≤ (b.extract pos b.size).size) := by simp; omega
    simp only [h1, h, ↓reduceDIte]

theorem getUInt32BE?_extract_shift (b : ByteArray) (pos off : Nat) :
    getUInt32BE? (b.extract pos b.size) off = getUInt32BE? b (pos + off) := by
  unfold getUInt32BE?
  by_cases h : pos + off + 4 ≤ b.size
  · have h1 : off + 4 ≤ (b.extract pos b.size).size := by simp; omega
    simp only [h1, h, ↓reduceDIte, ByteArray.getElem_extract]
    have e1 : pos + (off + 1) = pos + off + 1 := by omega
    have e2 : pos + (off + 2) = pos + off + 2 := by omega
    have e3 : pos + (off + 3) = pos + off + 3 := by omega
    simp only [e1, e2, e3]
  · have h1 : ¬ (off + 4 ≤ (b.extract pos b.size).size) := by simp; omega
    simp only [h1, h, ↓reduceDIte]

theorem getUInt64BE?_extract_shift (b : ByteArray) (pos off : Nat) :
    getUInt64BE? (b.extract pos b.size) off = getUInt64BE? b (pos + off) := by
  unfold getUInt64BE?
  by_cases h : pos + off + 8 ≤ b.size
  · have h1 : off + 8 ≤ (b.extract pos b.size).size := by simp; omega
    simp only [h1, h, ↓reduceDIte, ByteArray.getElem_extract]
    have e1 : pos + (off + 1) = pos + off + 1 := by omega
    have e2 : pos + (off + 2) = pos + off + 2 := by omega
    have e3 : pos + (off + 3) = pos + off + 3 := by omega
    have e4 : pos + (off + 4) = pos + off + 4 := by omega
    have e5 : pos + (off + 5) = pos + off + 5 := by omega
    have e6 : pos + (off + 6) = pos + off + 6 := by omega
    have e7 : pos + (off + 7) = pos + off + 7 := by omega
    simp only [e1, e2, e3, e4, e5, e6, e7]
  · have h1 : ¬ (off + 8 ≤ (b.extract pos b.size).size) := by simp; omega
    simp only [h1, h, ↓reduceDIte]

theorem getUInt16LE?_extract_shift (b : ByteArray) (pos off : Nat) :
    getUInt16LE? (b.extract pos b.size) off = getUInt16LE? b (pos + off) := by
  unfold getUInt16LE?
  by_cases h : pos + off + 2 ≤ b.size
  · have h1 : off + 2 ≤ (b.extract pos b.size).size := by simp; omega
    simp only [h1, h, ↓reduceDIte, ByteArray.getElem_extract]
    have e1 : pos + (off + 1) = pos + off + 1 := by omega
    simp only [e1]
  · have h1 : ¬ (off + 2 ≤ (b.extract pos b.size).size) := by simp; omega
    simp only [h1, h, ↓reduceDIte]

theorem getUInt32LE?_extract_shift (b : ByteArray) (pos off : Nat) :
    getUInt32LE? (b.extract pos b.size) off = getUInt32LE? b (pos + off) := by
  unfold getUInt32LE?
  by_cases h : pos + off + 4 ≤ b.size
  · have h1 : off + 4 ≤ (b.extract pos b.size).size := by simp; omega
    simp only [h1, h, ↓reduceDIte, ByteArray.getElem_extract]
    have e1 : pos + (off + 1) = pos + off + 1 := by omega
    have e2 : pos + (off + 2) = pos + off + 2 := by omega
    have e3 : pos + (off + 3) = pos + off + 3 := by omega
    simp only [e1, e2, e3]
  · have h1 : ¬ (off + 4 ≤ (b.extract pos b.size).size) := by simp; omega
    simp only [h1, h, ↓reduceDIte]

private theorem push_idx_lt (x : ByteArray) (c : UInt8) (k : Nat) (hk : k < x.size) :
    (x.push c)[k]'(by simp; omega) = x[k]'hk :=
  ByteArray.getElem_push_lt' x c hk

private theorem push_idx_eq (x : ByteArray) (c : UInt8) (k : Nat) (hk : k = x.size) :
    (x.push c)[k]'(by simp; omega) = c := by
  subst hk; exact ByteArray.getElem_push_eq' x c

theorem getUInt16BE?_pushUInt16BE (b : ByteArray) (v : UInt16) :
    getUInt16BE? (pushUInt16BE b v) b.size = some v := by
  unfold getUInt16BE? pushUInt16BE
  have hsz : b.size + 2 ≤ ((b.push (v >>> 8).toUInt8).push v.toUInt8).size := by simp
  simp only [hsz, ↓reduceDIte]
  rw [push_idx_lt _ _ _ (by simp), push_idx_eq _ _ _ rfl, push_idx_eq _ _ _ (by simp)]
  exact congrArg some (uint16_be_reassemble v)

theorem getUInt32BE?_pushUInt32BE (b : ByteArray) (v : UInt32) :
    getUInt32BE? (pushUInt32BE b v) b.size = some v := by
  unfold getUInt32BE? pushUInt32BE
  have hsz : b.size + 4 ≤
      ((((b.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8).size := by
    simp
  simp only [hsz, ↓reduceDIte]
  rw [push_idx_lt _ _ _ (by simp; omega), push_idx_lt _ _ _ (by simp; omega),
      push_idx_lt _ _ _ (by simp), push_idx_eq _ _ _ rfl]
  rw [push_idx_lt _ _ _ (by simp), push_idx_lt _ _ _ (by simp),
      push_idx_eq _ _ _ (by simp)]
  rw [push_idx_lt _ _ _ (by simp), push_idx_eq _ _ _ (by simp)]
  rw [push_idx_eq _ _ _ (by simp)]
  exact congrArg some (uint32_be_reassemble v)

theorem getUInt64BE?_pushUInt64BE (b : ByteArray) (v : UInt64) :
    getUInt64BE? (pushUInt64BE b v) b.size = some v := by
  unfold getUInt64BE? pushUInt64BE
  have hsz : b.size + 8 ≤
      ((((((((b.push (v >>> 56).toUInt8).push (v >>> 48).toUInt8).push (v >>> 40).toUInt8).push (v >>> 32).toUInt8).push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8).size := by
    simp
  simp only [hsz, ↓reduceDIte]
  rw [push_idx_lt _ _ _ (by simp +arith), push_idx_lt _ _ _ (by simp +arith),
      push_idx_lt _ _ _ (by simp +arith), push_idx_lt _ _ _ (by simp +arith),
      push_idx_lt _ _ _ (by simp +arith), push_idx_lt _ _ _ (by simp +arith),
      push_idx_lt _ _ _ (by simp +arith), push_idx_eq _ _ _ rfl]
  rw [push_idx_lt _ _ _ (by simp +arith), push_idx_lt _ _ _ (by simp +arith),
      push_idx_lt _ _ _ (by simp +arith), push_idx_lt _ _ _ (by simp +arith),
      push_idx_lt _ _ _ (by simp +arith), push_idx_lt _ _ _ (by simp +arith),
      push_idx_eq _ _ _ (by simp +arith)]
  rw [push_idx_lt _ _ _ (by simp +arith), push_idx_lt _ _ _ (by simp +arith),
      push_idx_lt _ _ _ (by simp +arith), push_idx_lt _ _ _ (by simp +arith),
      push_idx_lt _ _ _ (by simp +arith), push_idx_eq _ _ _ (by simp +arith)]
  rw [push_idx_lt _ _ _ (by simp +arith), push_idx_lt _ _ _ (by simp +arith),
      push_idx_lt _ _ _ (by simp +arith), push_idx_lt _ _ _ (by simp +arith),
      push_idx_eq _ _ _ (by simp +arith)]
  rw [push_idx_lt _ _ _ (by simp +arith), push_idx_lt _ _ _ (by simp +arith),
      push_idx_lt _ _ _ (by simp +arith), push_idx_eq _ _ _ (by simp +arith)]
  rw [push_idx_lt _ _ _ (by simp +arith), push_idx_lt _ _ _ (by simp +arith),
      push_idx_eq _ _ _ (by simp +arith)]
  rw [push_idx_lt _ _ _ (by simp +arith), push_idx_eq _ _ _ (by simp +arith)]
  rw [push_idx_eq _ _ _ (by simp +arith)]
  exact congrArg some (uint64_be_reassemble v)

theorem getUInt16LE?_pushUInt16LE (b : ByteArray) (v : UInt16) :
    getUInt16LE? (pushUInt16LE b v) b.size = some v := by
  unfold getUInt16LE? pushUInt16LE
  have hsz : b.size + 2 ≤ ((b.push v.toUInt8).push (v >>> 8).toUInt8).size := by simp
  simp only [hsz, ↓reduceDIte]
  rw [push_idx_lt _ _ _ (by simp), push_idx_eq _ _ _ rfl, push_idx_eq _ _ _ (by simp)]
  exact congrArg some (uint16_le_reassemble v)

theorem getUInt32LE?_pushUInt32LE (b : ByteArray) (v : UInt32) :
    getUInt32LE? (pushUInt32LE b v) b.size = some v := by
  unfold getUInt32LE? pushUInt32LE
  have hsz : b.size + 4 ≤
      ((((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8).size := by
    simp
  simp only [hsz, ↓reduceDIte]
  rw [push_idx_lt _ _ _ (by simp +arith), push_idx_lt _ _ _ (by simp +arith),
      push_idx_lt _ _ _ (by simp +arith), push_idx_eq _ _ _ rfl]
  rw [push_idx_lt _ _ _ (by simp +arith), push_idx_lt _ _ _ (by simp +arith),
      push_idx_eq _ _ _ (by simp +arith)]
  rw [push_idx_lt _ _ _ (by simp +arith), push_idx_eq _ _ _ (by simp +arith)]
  rw [push_idx_eq _ _ _ (by simp +arith)]
  exact congrArg some (uint32_le_reassemble v)

end NetCore.Spec
