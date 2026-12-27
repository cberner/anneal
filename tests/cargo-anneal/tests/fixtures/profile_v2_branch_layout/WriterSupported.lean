-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterEntry
import LeafInputSpec
import SharedSeed
import Anneal.MirWp.V2Memory.Core
import Init.Data.List.TakeDrop

namespace LeafTypes
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open LeafInput LeafBuild Spec PageInput
open Anneal.MirWp

-- The initialization guard in SharedEntry tests a subset of the static
-- checks. Reuse admission so entry does not reduce the whole body again.
theorem supported {p : Program} {b : Body}
    (ok : BodyStaticAdmittedTb p b = true) : SharedEntry.Supported b := by
  unfold BodyStaticAdmittedTb at ok
  simp only [Bool.and_assoc, Bool.and_eq_true_iff, Bool.not_eq_true'] at ok
  let ⟨_, _, _, concrete, count, bounds, discr, casts, cond, loans, _, types, _,
    mixed, _⟩ := ok
  have check (x y : Bool) (h : (!x || y) = true) : (x && !y) = false := by
    cases x <;> cases y <;> cases h <;> rfl
  unfold SharedEntry.Supported
  rw [concrete, count, bounds, discr, casts, cond, check _ _ loans, types, mixed]
  rfl

-- The backing page and both inputs are whole allocations. The same
-- check covers mutable and shared byte slices, including empty slices.
theorem sliceRef {m : MemoryState} {id : Nat} {mode : Mutability} {xs : Bytes}
    (found : findAllocation id m.allocations =
      some ⟨id, 0, mode, storage xs, true⟩)
    (small : xs.length < isizeMaxBytes) :
    refValidInMem m mode (.slice (.int .i8 false)) (arg id xs) = .ok () := by
  have init (ys : Bytes) : isSliceAllInit (storage ys) = true := by
    induction ys with
    | nil => rfl
    | cons _ _ ih => exact ih
  have size : (storage xs).length = xs.length := List.length_map _
  have bound : isInBounds ⟨id, 0, mode, storage xs, true⟩ 0 xs.length =
      true := by
    change Nat.ble (0 + xs.length) (storage xs).length = true
    rw [Nat.zero_add, size]
    exact Nat.ble_eq_true_of_le (Nat.le_refl _)
  have mutOk : (mode.beq .mut && Nat.blt 0 xs.length && !mode.beq .mut) =
      false := by
    cases mode with
    | shared => rfl
    | «mut» =>
      rw [show (!Mutability.beq .mut .mut) = false from rfl, Bool.and_false]
  unfold arg
  apply refValidInMem_of_sliceCheck (v := arg id xs)
  unfold sliceFromRawPartsCheck sliceRefRawCheck
  dsimp only
  rw [toNat_uint64_ofNat_lt (Nat.lt_trans small (by decide)), Nat.mul_one,
    blt_true_of_lt small, found]
  dsimp only
  rw [show (0 : UInt64).toNat = 0 from rfl, bound, mutOk]
  change (if !isSliceAllInit ((storage xs).take xs.length)
    then Except.error FaultKind.undefined else .ok (arg id xs)) = _
  rw [isSliceAllInit_take _ _ (init xs)]
  rfl

end LeafTypes
