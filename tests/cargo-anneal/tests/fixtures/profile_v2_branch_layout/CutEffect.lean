-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CutEffectSpec
import TreeEffect
import CutBulk
import SingleLookup

namespace TreeFlow.Cut
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

theorem law (pages : PageLog.Law) (delete : DeleteLaw) : Law := by
  intro a d s xs support free base entry saved ne legal
  have valid : leaf a.c s a.p xs := base _ _ entry
  have cnt : a.n = xs.length := (LeafEdit.positions valid saved).1
  have ok : Legal a.n a.ids := by rw [cnt]; exact legal
  have budget := delete a.c d s a.p xs a.page a.ids false support free base
    entry saved ne legal (fun h => nomatch h)
  let ⟨len, _, _, count, bytes, drop, join, _, _⟩ := budget
  refine ⟨a.execute ne ok, ?_, count, bytes, ?_, join, ?_⟩
  · intro i eq
    have legal' : Legal a.n [i] := by rw [← eq]; exact ok
    let ⟨_, _, bounds, _⟩ := LeafEdit.cuts_le valid saved
      (Nat.le_succ i) (legal'.2 _ (.head _))
    exact Single.execute _ legal' bounds
  · refine drop.trans ?_
    unfold survivorsOf
    unfold n at cnt
    rw [cnt] at len
    rw [← List.length_eq_zero_iff, ← count, cnt, Nat.sub_eq_zero_iff_le]
    exact ⟨fun h => Nat.le_of_eq h.symm, fun h => Nat.le_antisymm len h⟩
  intro single allow own old oneRow grant
  let ⟨_, _, _, _, _, _, _, retire, permit⟩ :=
    delete a.c d s a.p xs a.page a.ids single support free base
      entry saved ne legal oneRow
  refine verified pages support free base ?_
  unfold requests
  cases decision : a.choice with
  | delete => exact ⟨retire, trivial⟩
  | merge => exact ⟨retire, trivial⟩
  | rebuild =>
    let ⟨erase, _, copy⟩ := permit decision
    cases permission : fast allow own .rebuild with
    | true => exact ⟨erase, trivial⟩
    | false =>
      have off : fast allow own a.choice = false := by rw [decision, permission]
      let ⟨fresh, buf⟩ := grant decision off
      exact freshThenRetire (copy a.q old fresh buf) fresh entry

end TreeFlow.Cut
