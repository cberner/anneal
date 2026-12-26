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

noncomputable def cursor (a : BranchArgs) (i : Nat) :=
  put (put (put (put empty 62 (some (.range (i + 1) a.nodes.length)))
    42 (some (writer 0))) 31 (some (grant 0))) 1 (some a.input)

theorem sequence (a : BranchArgs) (arity : a.ps.length = a.ks.length + 1)
    (n i : Nat) (count : i + n = a.ks.length) :
    Run body_1 (ok (grant 0)) 22 (a.cursor i) (a.writes 0 i i n) := by
  induction n generalizing i with
  | zero =>
    have stop : a.nodes.length ≤ i + 1 := by
      rw [a.sizes.1, arity, ← count]
      exact Nat.le_refl _
    refine .stop rfl stop (.jump rfl (.call rfl (.jump rfl (.done rfl rfl))))
  | succ n ih =>
    have hi : i < a.ks.length := by
      rw [← count]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have hp : i + 1 < a.ps.length := by
      rw [arity]
      exact Nat.succ_lt_succ hi
    have more : i + 1 < a.nodes.length := by rw [a.sizes.1]; exact hp
    have one : ¬i + 1 < 1 := Nat.not_lt_of_ge (Nat.succ_pos i)
    let ⟨keyAt, k⟩ := a.bytes i hi
    let ⟨ptrAt, p⟩ := a.page (i + 1) hp
    rw [writes, nth, p, k]
    refine .more rfl more (.jump rfl (.check rfl one (.index rfl keyAt (.jump rfl ?_))))
    refine .index rfl ptrAt (.index rfl ptrAt (.check rfl one (.call rfl (.jump rfl ?_))))
    refine .trim [1, 31, 42, 62] (ih (i + 1) ?_)
    rw [Nat.add_right_comm i 1 n, Nat.add_assoc]
    exact count

theorem single (a : BranchArgs) (arity : a.ps.length = a.ks.length + 1)
    (count : a.ks.length < 65536) : a.Single := by
  have add : ¬2 ^ 64 ≤ a.keys.length + 1 := by
    rw [a.sizes.2]
    exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt count (by decide))
  have same : a.nodes.length = a.keys.length + 1 := by
    rw [a.sizes.1, a.sizes.2, arity]
  have pos : 0 < a.ps.length := by
    rw [arity]
    exact Nat.succ_pos _
  let ⟨idx, num⟩ := a.page 0 pos
  unfold Single Trace build first
  rw [← a.sizes.2, num]
  refine .jump rfl (.jump rfl (.check rfl add (.yes rfl same (.jump rfl ?_))))
  refine .call rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl ?_)))))
  refine .jump rfl (.call rfl (.index rfl idx (.index rfl idx (.call rfl ?_))))
  refine .trim [1, 31, 42] ?_
  change Run _ _ 19 (put (put (put empty 42 (some (writer 0)))
    31 (some (grant 0))) 1 (some a.input)) _
  refine .jump rfl (.jump rfl (.jump rfl ?_))
  refine .trim [1, 31, 42, 62] (a.sequence arity a.keys.length 0 ?_)
  rw [Nat.zero_add, a.sizes.2]

end Dispatch.BranchArgs
