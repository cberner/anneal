-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.LeBytesBridge
public import Anneal.MiriTreeBorrows.Memory

public section

/-! Values of type `usize`: arithmetic, and their bytes in memory. -/

namespace Anneal.MiriTreeBorrows

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.V2Memory.Internal Anneal.Generic

/-- The value of type `usize` that is `n`. -/
@[expose] noncomputable def usize (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

theorem usize_bits {n : Nat} (h : n < Nat.pow 2 64) :
    (BitVec.ofNat 128 n).toNat = n :=
  toNat_bvOfNat_128 (Nat.lt_trans h (by decide))

theorem usize_valid {n : Nat} (h : n < Nat.pow 2 64) :
    checkValV2 (usize n) (.int .isize false) = true :=
  checkVal_scalar_of_toNat_lt (w := .isize) (s := false)
    (x := BitVec.ofNat 128 n) (by rw [usize_bits h]; exact h)

theorem usize_mul {a b : Nat} (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    evalBinOp .mulWithOverflow (usize a) (usize b) =
      .ok (.tuple [usize (Nat.mod (a * b) (Nat.pow 2 64)),
        .bool (decide (Nat.pow 2 64 ≤ a * b))]) := by
  have h := evalBinOp_mulWithOverflow_unsigned_eq .isize
    (b₁ := BitVec.ofNat 128 a) (b₂ := BitVec.ofNat 128 b)
    (by rw [usize_bits ha]; exact ha) (by rw [usize_bits hb]; exact hb)
  rw [usize_bits ha, usize_bits hb] at h
  exact h

/-- The product without overflow checks. -/
theorem usize_mul_wrapping {a b : Nat} (ha : a < Nat.pow 2 64)
    (hb : b < Nat.pow 2 64) :
    evalBinOp .mul (usize a) (usize b) =
      .ok (usize (Nat.mod (a * b) (Nat.pow 2 64))) := by
  have h := evalBinOp_mul_unsigned_eq .isize
    (b₁ := BitVec.ofNat 128 a) (b₂ := BitVec.ofNat 128 b)
    (by rw [usize_bits ha]; exact ha) (by rw [usize_bits hb]; exact hb)
  rw [usize_bits ha, usize_bits hb] at h
  exact h

theorem usize_add {a b : Nat} (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    evalBinOp .addWithOverflow (usize a) (usize b) =
      .ok (.tuple [usize (Nat.mod (a + b) (Nat.pow 2 64)),
        .bool (decide (Nat.pow 2 64 ≤ a + b))]) := by
  have h := evalBinOp_addWithOverflow_unsigned_eq .isize
    (b₁ := BitVec.ofNat 128 a) (b₂ := BitVec.ofNat 128 b)
    (by rw [usize_bits ha]; exact ha) (by rw [usize_bits hb]; exact hb)
  rw [usize_bits ha, usize_bits hb] at h
  exact h

private theorem decide_congr {p q : Prop} [Decidable p] [hd : Decidable q]
    (h : p ↔ q) : decide p = decide q := by
  cases hd with
  | isTrue hq => exact decide_eq_true (h.mpr hq)
  | isFalse hq => exact decide_eq_false (fun hp => hq (h.mp hp))

private theorem usize_decode {n : Nat} (h : n < Nat.pow 2 64) :
    decodeScalar ⟨.isize, false, BitVec.ofNat 128 n⟩ = Int.ofNat n := by
  rw [decodeScalar_unsigned_of_lt (by rw [usize_bits h]; exact h),
    usize_bits h]

theorem usize_le {a b : Nat} (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    evalBinOp .le (usize a) (usize b) = .ok (.bool (decide (a ≤ b))) := by
  unfold usize
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.2.1, usize_decode ha,
    usize_decode hb, decide_congr (int_ofNat_le_iff _ _)]

theorem usize_lt {a b : Nat} (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    evalBinOp .lt (usize a) (usize b) = .ok (.bool (decide (a < b))) := by
  unfold usize
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.1, usize_decode ha,
    usize_decode hb, decide_congr (int_ofNat_lt_iff _ _)]

theorem usize_ne {a b : Nat} (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    evalBinOp .ne (usize a) (usize b) = .ok (.bool (decide (a ≠ b))) := by
  unfold usize
  rw [(evalBinOp_cmp_eq .isize false _ _).2.1, usize_decode ha,
    usize_decode hb]
  refine congrArg (fun b => Except.ok (Val.bool b)) ?_
  change (!decide (Int.ofNat a = Int.ofNat b)) = decide (¬ a = b)
  cases Nat.decEq a b with
  | isTrue h =>
    rw [h, decide_eq_true rfl, decide_eq_false (fun h => h rfl)]
    rfl
  | isFalse h =>
    rw [decide_eq_false (fun he => h (Int.ofNat.inj he)), decide_eq_true h]
    rfl

theorem usize_eq {a b : Nat} (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    evalBinOp .eq (usize a) (usize b) = .ok (.bool (decide (a = b))) := by
  unfold usize
  rw [(evalBinOp_cmp_eq .isize false _ _).1, usize_decode ha, usize_decode hb]
  refine congrArg (fun b => Except.ok (Val.bool b)) ?_
  change decide (Int.ofNat a = Int.ofNat b) = _
  exact decide_congr ⟨Int.ofNat.inj, fun h => congrArg _ h⟩

/-- An argument of type `usize`. -/
theorem usize_of_valid {v : Val} (h : checkValV2 v (.int .isize false) = true) :
    ∃ n, n < Nat.pow 2 64 ∧ v = usize n := by
  let ⟨x, hv, hx⟩ := checkValV2_int_iff.mp h
  refine ⟨x.toNat, ?_, ?_⟩
  · rw [← hx, toNat_truncateBits]
    exact Nat.mod_lt _ (by decide)
  · unfold usize
    rw [hv]
    exact congrArg (fun b => Val.scalar ⟨.isize, false, b⟩)
      (bitVec_eq_of_toNat_eq (toNat_bvOfNat_128 x.isLt).symm)

/-- A `usize` in memory -/
theorem usize_of_stored {m : MemoryState} {aid : AllocId} {a : Allocation}
    {off : Nat} {lay : LayoutData} {v : Val}
    (h : Stored m aid a off lay (.int .isize false) v) :
    ∃ n, n < Nat.pow 2 64 ∧ v = usize n := by
  have h : decodeVal profileV2TargetEndian (.int .isize false)
    ((a.bytes.drop off).take lay.size) = .ok (some v) := h.decodes
  unfold decodeVal at h
  dsimp only at h
  rw [show layoutOfTy (.int .isize false) = some ⟨8, 3⟩ from rfl] at h
  dsimp only at h
  have ⟨_, h⟩ := ite_err_eq_ok h
  have h : (match initBytes? ((a.bytes.drop off).take lay.size) with
    | none => (.ok none : Except FaultKind (Option Val))
    | some raw =>
      match evalConstLit (.int .isize false)
          (.scalar (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)))
        with
      | .ok v => .ok (some v)
      | .error k => .error k) = .ok (some v) := h
  cases hi : initBytes? ((a.bytes.drop off).take lay.size) with
  | none => rw [hi] at h; cases h
  | some raw =>
    rw [hi] at h
    dsimp only at h
    cases hc : evalConstLit (.int .isize false)
        (.scalar (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw))) with
    | error k => rw [hc] at h; cases h
    | ok w =>
      rw [hc] at h
      cases h
      unfold evalConstLit at hc
      have ⟨_, hc⟩ := ite_err_eq_ok hc
      cases hc
      exact usize_of_valid (checkValV2_int_iff.mpr
        ⟨_, rfl, truncateBits_idem .isize _⟩)

/-- The bytes of a `usize`, in the byte order of the target. -/
@[expose] noncomputable def usizeBytes (n : Nat) : List AllocByte :=
  (encodeUInt profileV2TargetEndian (intLayout .isize).size n).map
    (.init · none)

theorem usizeBytes_length (n : Nat) : (usizeBytes n).length = 8 := rfl

theorem usizeBytes_plain (n : Nat) :
    tbBytesHaveNoProv (usizeBytes n) = true := rfl

theorem usize_encodes {n : Nat} (h : n < Nat.pow 2 64) :
    encodeValV2 profileV2TargetEndian (.int .isize false) (usize n) =
      .ok (usizeBytes n) := by
  change (if !checkValV2 (usize n) (.int .isize false) then
      Except.error FaultKind.unsupported
    else if !checkVal (usize n) (.int .isize false) then
      Except.error FaultKind.unsupported
    else Except.ok ((encodeUInt profileV2TargetEndian (intLayout .isize).size
      (BitVec.ofNat 128 n).toNat).map (fun b => AllocByte.init b none))) = _
  rw [usize_valid h, show checkVal (usize n) (.int .isize false) = true from
    usize_valid h, usize_bits h]
  rfl

theorem usize_decodes {n : Nat} (h : n < Nat.pow 2 64) :
    decodeValV2 profileV2TargetEndian (.int .isize false) (usizeBytes n) =
      .ok (some (usize n)) := by
  have hraw : decodeUInt profileV2TargetEndian
      (encodeUInt profileV2TargetEndian (intLayout .isize).size n) = n :=
    (LeBytesBridge.decodeUInt_encodeUInt _ _ n).trans (Nat.mod_eq_of_lt h)
  have hlit : evalConstLit (.int .isize false) (.scalar (BitVec.ofNat 128 n)) =
      .ok (usize n) := by
    change (if truncateBits .isize (BitVec.ofNat 128 n) != BitVec.ofNat 128 n
        then Except.error FaultKind.unsupported
      else Except.ok (Val.scalar
        ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 n)⟩)) = _
    rw [truncateBits_ofNat_of_lt .isize h,
      ite_bool_false (bne_self_eq_false _)]
    rfl
  change decodeVal profileV2TargetEndian (.int .isize false) (usizeBytes n) = _
  unfold decodeVal
  dsimp only
  rw [show layoutOfTy (.int .isize false) = some ⟨8, 3⟩ from rfl]
  dsimp only
  rw [usizeBytes_length, ite_false_of (by exact fun h => nomatch h)]
  unfold usizeBytes
  rw [LeBytesBridge.initBytes?_map_init]
  dsimp only
  rw [hraw, hlit]
  rfl

/-- A `usize` that has moved to an allocation of its own. -/
theorem usize_slot {m : MemoryState} {n : Nat} (hm : CanonicalMem m)
    (hn : n < Nat.pow 2 64) :
    Stored (withSlot m 3 (usizeBytes n)) m.nextAllocId
      (slotOf m 3 (usizeBytes n)) 0 ⟨8, 3⟩ (.int .isize false) (usize n) :=
  slot_stored hm rfl (usizeBytes_length n) (by decide) (by decide)
    (usize_decodes hn)

theorem usize_slot_frame (keep : AllocId → Bool) {m : MemoryState} (n : Nat)
    (hm : CanonicalMem m) :
    MemFrameExt keep m (withSlot m 3 (usizeBytes n)) :=
  (slot_frame keep hm (by rw [usizeBytes_length]; decide) (by decide)).1

/-- A reference to a `usize` in memory is valid. -/
theorem usize_ref {m : MemoryState} {aid : AllocId} {a : Allocation}
    {off : UInt64} {lay : LayoutData} {n : Nat} {req : Mutability}
    (h : Stored m aid a off.toNat lay (.int .isize false) (usize n)) :
    refValidInMem m req (.int .isize false) (.ptr ⟨some aid, off, .isize⟩) =
      .ok () :=
  h.valid rfl rfl rfl rfl rfl rfl rfl rfl

end Anneal.MiriTreeBorrows

end
