-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CallerSpec
import BuilderPlanProofs
import DispatchLeaf
import DispatchBranch
import DispatchSplit
import DispatchRequest
import DispatchCode

namespace PageLog
open Spec BuilderBudget

theorem supply {c : Config} {d : Directory} {p : Page} {op : Op}
    (ready : Ready c d p op) : Supplied c op := by
  cases op with
  | buildLeaf old xs =>
    have size := Nat.lt_of_le_of_lt ready.2.1.room ready.2.1.slice
    have fit := Nat.lt_trans size (by decide : 2 ^ 63 < 2 ^ 64)
    exact ⟨Dispatch.leaf c xs
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fit),
      Dispatch.leafRequest _ _ _ ready.2.2.2.1 fit⟩
  | buildBranch old ps ks sums =>
    have size := Nat.lt_of_le_of_lt ready.2.1.room ready.2.1.slice
    have fit := Nat.lt_trans size (by decide : 2 ^ 63 < 2 ^ 64)
    exact ⟨Dispatch.BranchArgs.single _ ready.2.2.2.2.1
      (Nat.lt_succ_of_le ready.2.2.2.1), Dispatch.branchRequest _ _ _ fit⟩
  | _ => trivial

theorem supplied : SupplyLaw := by
  intro evidence c d s rs
  induction rs generalizing d s with
  | nil => exact fun _ _ => trivial
  | cons r rs ih =>
    intro ready runs
    let ⟨pre, out, did, present, clear, next⟩ := runs
    exact ⟨⟨supply ready.1, pre⟩, out, did, present, clear,
      ih _ _ ready.2 next⟩

theorem promote : Promote := by
  intro c ps ks sums supported keys valid width arity cap split i l r jobs
  have pos : 0 < ks.length := Nat.lt_of_lt_of_le (by decide : 0 < 3) split.1
  have nonempty : ks ≠ [] := by
    intro e
    rw [e] at pos
    exact Nat.not_lt_zero _ pos
  let ⟨left, right⟩ :=
    (branchPlan c ps ks supported.1 keys valid width arity nonempty cap).2 split
  refine ⟨Dispatch.BranchArgs.split _ arity split.1 cap, ?_⟩
  intro d a b old new freshA freshB spaceA spaceB fitsA fitsB
  exact ⟨left _ a old _ freshA spaceA fitsA,
    right _ b new _ freshB spaceB fitsB, trivial⟩

end PageLog
