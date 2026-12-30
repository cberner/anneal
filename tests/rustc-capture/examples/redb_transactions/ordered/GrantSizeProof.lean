-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrantSizeClient

namespace MVCC.GrantSize

theorem rounded (n k : Nat) : ceil n ≤ k ↔ n ≤ 2 ^ k := by
  cases n with
  | zero => exact iff_of_true (Nat.zero_le _) (Nat.zero_le _)
  | succ n =>
    cases n with
    | zero => exact iff_of_true (Nat.zero_le _) (Nat.pow_pos (by decide : 0 < 2))
    | succ m => exact Nat.log2_lt (Nat.succ_ne_zero m)

theorem bit (n : Nat) : exactPower n = true ↔ ∃ k, n = 2 ^ k := by
  constructor
  · intro eq
    exact ⟨ceil n, beq_iff_eq.mp eq⟩
  · rintro ⟨k, rfl⟩
    have le := (rounded (2 ^ k) k).mpr (Nat.le_refl _)
    have hi := (rounded (2 ^ k) (ceil (2 ^ k))).mp (Nat.le_refl _)
    exact beq_iff_eq.mpr (Nat.le_antisymm hi
      (Nat.pow_le_pow_right (by decide : 0 < 2) le))

theorem needed (n q : Nat) {size} (positive : 0 < size) : units size n ≤ q ↔ n ≤ size * q := by
  cases n with
  | zero => exact iff_of_true (Nat.zero_le _) (Nat.zero_le _)
  | succ m =>
    rw [Nat.mul_comm]
    exact Nat.div_lt_iff_lt_mul positive

theorem law : Law := by
  refine ⟨rounded, bit, ?_⟩
  intro size n positive supported
  have least (k : Nat) : order size n ≤ k ↔ n ≤ size * 2 ^ k :=
    (rounded _ _).trans (needed n _ positive)
  have fits := (least _).mp (Nat.le_refl (order size n))
  have minimal := fun k => (least k).mpr
  have bound : 2 ^ order size n ≤ 2 ^ 20 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) supported
  refine ⟨⟨fun q => needed n q positive, fits, minimal,
    Nat.lt_of_le_of_lt bound (by decide), Nat.lt_of_le_of_lt supported (by decide), bit _⟩, ?_⟩
  intro p same
  rw [Pages.capacity, same]
  exact ⟨fits, fun _ => minimal _⟩

end MVCC.GrantSize
