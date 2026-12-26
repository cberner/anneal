-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DispatchChildren

namespace Dispatch.BranchArgs
open Spec BuildMir

def pairResult (a : BranchArgs) (cut : Nat) :=
  ok (.fields [grant 0, a.key cut, grant 1])

noncomputable def rightCursor (a : BranchArgs) (cut i : Nat) :=
  pack [(1, a.input), (31, .word cut), (44, a.key cut), (63, grant 0),
    (135, grant 1), (146, writer 1), (180, .range i a.keys.length)]

theorem right (a : BranchArgs) (arity : a.ps.length = a.ks.length + 1)
    (len : a.ks.length < 2 ^ 64) (cut n i j : Nat)
    (count : i + n = a.ks.length) (localIndex : i = cut + 1 + j) :
    Run body_2 (a.pairResult cut) 69 (a.rightCursor cut i)
      (a.writes 1 i j n) := by
  induction n generalizing i j with
  | zero =>
    have stop : a.keys.length ≤ i := by
      rw [a.sizes.2, ← count]
      exact Nat.le_refl _
    refine .stop rfl stop (.jump rfl (.call rfl (.jump rfl (.done rfl rfl))))
  | succ n ih =>
    have hi : i < a.ks.length := by
      rw [← count]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have hp : i + 1 < a.ps.length := by
      rw [arity]
      exact Nat.succ_lt_succ hi
    have more : i < a.keys.length := by
      rw [a.sizes.2]
      exact hi
    have add := Nat.not_le_of_gt (Nat.lt_of_le_of_lt hi len)
    have pos : cut + 1 ≤ i := by
      rw [localIndex]
      exact Nat.le_add_right _ _
    have sub := Nat.not_lt_of_ge (Nat.le_of_succ_le pos)
    have one := Nat.not_lt_of_ge (Nat.le_sub_of_add_le (Nat.add_comm 1 cut ▸ pos))
    let ⟨keyAt, k⟩ := a.bytes i hi
    let ⟨ptrAt, p⟩ := a.page (i + 1) hp
    have slot : i - cut - 1 = j := by
      rw [Nat.sub_sub, localIndex, Nat.add_sub_cancel_left]
    rw [writes, nth, p, k]
    refine .more rfl more (.jump rfl (.index rfl keyAt (.jump rfl ?_)))
    refine .check rfl add (.index rfl ptrAt (.check rfl add (.index rfl ptrAt ?_)))
    refine .check rfl sub (.check rfl one ?_)
    rw [← slot]
    refine .call rfl (.jump rfl ?_)
    rw [slot]
    refine .trim [1, 31, 44, 63, 135, 146, 180] (ih (i + 1) (j + 1) ?_ ?_)
    · rw [Nat.add_right_comm i 1 n, Nat.add_assoc]
      exact count
    · rw [localIndex, Nat.add_assoc (cut + 1) j 1]

end Dispatch.BranchArgs
