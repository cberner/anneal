-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedFrame
import SharedArith
import SharedOption
import PageInputSpec
import Anneal.MirWp.V2Memory.Core
import Init.Data.List.Lemmas

namespace SharedGet
open SharedHeap Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open PageInput TbTrace

abbrev byte := MirTy.int .i8 false
abbrev refBytes := MirTy.ref .shared (.slice byte)
abbrev slice (l r : Nat) :=
  Val.slicePtr ⟨some 1, UInt64.ofNat l, .isize⟩ (UInt64.ofNat (r - l))

variable {xs : Spec.Bytes} {l r : Nat}

theorem offset {n : Nat} (h : n < isizeMaxBytes) :
    (UInt64.ofNat n).toNat = n :=
  toNat_uint64_ofNat_lt (Nat.lt_trans h (by decide))

private theorem checked {m : MemoryState} {mode : Mutability}
    (lookup : findAllocation 1 m.allocations =
      some ⟨1, 0, mode, storage xs, true⟩)
    (small : xs.length < isizeMaxBytes) :
    sliceFromRawPartsCheck m false 1 0 base (UInt64.ofNat xs.length) =
      .ok (view xs) := by
  let a : Allocation := ⟨1, 0, mode, storage xs, true⟩
  have room : isInBounds a 0 xs.length = true := by
    change Nat.ble (0 + xs.length) (storage xs).length = true
    rw [Nat.zero_add,
      show (storage xs).length = xs.length from List.length_map _]
    exact Nat.ble_eq_true_of_le (Nat.le_refl _)
  have init (bs : Spec.Bytes) : isSliceAllInit (storage bs) = true := by
    induction bs with
    | nil => rfl
    | cons _ _ ih => exact ih
  dsimp only [sliceFromRawPartsCheck, sliceRefRawCheck, base]
  rw [offset small, Nat.mul_one, blt_true_of_lt small, lookup]
  dsimp only
  rw [show (0 : UInt64).toNat = 0 from rfl, room]
  change (if !isSliceAllInit ((storage xs).take xs.length)
    then Except.error FaultKind.undefined else .ok (view xs)) = _
  rw [isSliceAllInit_take _ _ (init xs)]
  rfl

-- Both calls check the full page before advancing its pointer. The
-- offset may equal the length for an empty slice at the end of the page.
theorem subslice {m : MemoryState} {mode : Mutability}
    (lookup : findAllocation 1 m.allocations =
      some ⟨1, 0, mode, storage xs, true⟩)
    (small : xs.length < isizeMaxBytes) (lr : l ≤ r) (bound : r ≤ xs.length) :
    execSliceSubsliceOutcome m .shared .shared byte base
      (UInt64.ofNat xs.length) (UInt64.ofNat l).toNat (UInt64.ofNat r).toNat =
        .ok (slice l r) m := by
  have page := checked lookup small
  have valid := refValidInMem_of_sliceCheck (reqMut := .shared) page
  have hi := Nat.lt_of_le_of_lt bound small
  have room := Nat.le_trans lr bound
  have add := ptrAddInMem_u8_of_sliceCheck l page
    (by rw [offset small]; exact room)
  unfold execSliceSubsliceOutcome
  rw [offset hi, offset (Nat.lt_of_le_of_lt lr hi),
    ite_bool_false (b := !(isSizedNoRefV2Ty byte || isSharedRecord byte &&
      Mutability.beq .shared .shared && Mutability.beq .shared .shared)) rfl,
    ite_bool_false (b := Mutability.beq .shared .shared &&
      Mutability.beq .shared .mut) rfl, valid]
  dsimp only
  rw [offset small, Nat.ble_eq_true_of_le lr, Nat.ble_eq_true_of_le bound,
    show layoutOfTyV2 byte = some ⟨1, 0⟩ from rfl]
  dsimp only
  rw [add]
  dsimp only [base]
  rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add]
  rfl

end SharedGet

namespace SharedWord
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open TbTrace SharedUse Spec Anneal.MirWp Anneal.InitLemmas

variable {m n i : Nat} {s : StateTb} {tv tv' : TbTagVal} {tys : List MirTy}
  {ls : Slots} {ts : TbTrace.Tags} {a b : Operand}

private theorem bits_nat (small : m < 18446744073709551616) :
    (BitVec.ofNat 128 m).toNat = m :=
  bv_toNat_ofNat_of_lt
    (Nat.lt_of_lt_of_le small (intWidthModulus_le_pow_128 .isize))

-- Evaluate the second operand with the locals and tags left by the first.
-- Constructing the range requires no ordering between its endpoints.
theorem aggregateRange (hm : m < 18446744073709551616)
    (hn : n < 18446744073709551616)
    (start : evalOperandToSlotTb tys ls ts s a =
      .ok (usize, some (word m), tv, ls₁, ts₁, s₁))
    (stop : evalOperandToSlotTb tys ls₁ ts₁ s₁ b =
      .ok (usize, some (word n), tv', ls₂, ts₂, s₂)) :
    evalRvalueTb {} (some i) tys ls ts s (.range usize)
        (.aggregateRange usize a b) [] =
      .ok (.range (UInt64.ofNat m) (UInt64.ofNat n), .none, ls₂, ts₂, s₂) := by
  simp only [evalRvalueTb, start, stop, word, bits_nat hm, bits_nat hn]
  rfl

theorem range_ok :
    checkValV2 (.range (UInt64.ofNat m) (UInt64.ofNat n)) (.range usize) =
      true := rfl

end SharedWord
