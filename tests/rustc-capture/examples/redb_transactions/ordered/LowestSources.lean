-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LowestExtentClient
import LowestPlanProof

namespace MVCC.LowestExtent
open BitmapOps Buddy

variable {a b c : Grid} {p q : M1.Page} {z d x y : Nat}

theorem Available.later (found : Available a z d x) (le : x ≤ y) : Available a z d y := by
  obtain ⟨p, ok, free, bound⟩ := found
  exact ⟨p, ok, free, Nat.le_trans bound le⟩

theorem Available.weaken (found : Available a z d x) {k} (le : k ≤ d) :
    Available a z k x := by
  obtain ⟨p, ok, free, bound⟩ := found
  exact ⟨p, ⟨ok.1, Nat.le_trans le ok.2⟩, free, bound⟩

theorem newBit {value} (cleared : used (BitmapOps.put a p value) q = false) :
    q = p ∧ value = false ∨ used a q = false := by
  rcases BitmapPool.comparePage q p with eq | eq
  · subst q
    rw [BitmapOps.same] at cleared
    exact .inl ⟨rfl, cleared⟩
  rw [different _ _ _ _ eq] at cleared
  exact .inr cleared

theorem firstHalf (z i n) : (whole z i n).start ≤ (right z i n).start := by
  rw [← start_eq]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

-- Marking a block never introduces a new source. A split makes a new
-- right half available, but its address is above the original start.
theorem taken (sources : Sources a z d b) (eligible : Eligible z d p)
    (hit : Reservation.Take b p c) :
    Available a z d p.start ∧ Sources a z d c := by
  induction hit with
  | @hit p hints found =>
    refine ⟨sources p eligible (leafHit _ _ 0 _ found), ?_⟩
    intro q ok free
    rcases newBit free with ⟨_, bad⟩ | old
    · cases bad
    · exact sources q ok old
  | @split r i n c parent ih =>
    obtain ⟨found, free⟩ := ih ⟨eligible.1, Nat.le_succ_of_le eligible.2⟩
    refine ⟨(start_eq r i n).symm ▸ found, ?_⟩
    intro q ok fresh
    rcases newBit fresh with ⟨eq, _⟩ | old
    · subst q; exact found.later (firstHalf _ _ _)
    · exact free q ok old

theorem parentSource (sources : Sources a z d b) (eligible : Eligible z d p)
    (source : Available a z d p.start) (buddyFree : used b (buddy p) = false) :
    Available a z d (parent p).start := by
  have initial := start_eq p.region (parent p).index p.order
  rcases pair p with ⟨first, _⟩ | ⟨_, first⟩
  · have eq : p.start = (parent p).start := (congrArg M1.Page.start first).trans initial
    exact eq ▸ source
  · have eq : (buddy p).start = (parent p).start := (congrArg M1.Page.start first).trans initial
    exact eq ▸ sources (buddy p) eligible buddyFree

theorem returned (sources : Sources a z d b) (eligible : Eligible z d p)
    (source : Available a z d p.start) (release : BitmapPool.Give b p c) :
    Sources a z d c := by
  induction release with
  | clear =>
    intro q ok free
    rcases newBit free with ⟨eq, _⟩ | old
    · subst q; exact source
    · exact sources q ok old
  | merge free _ ih =>
    refine ih ?_ ⟨eligible.1, Nat.le_succ_of_le eligible.2⟩
      (parentSource sources eligible source free)
    intro q ok available
    rcases newBit available with ⟨_, bad⟩ | old
    · cases bad
    · exact sources q ok old

end MVCC.LowestExtent
