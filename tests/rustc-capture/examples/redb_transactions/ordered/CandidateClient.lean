-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Candidate
import LowestPlanClient

namespace MVCC.Candidate.Client
open TakePlan.Client (layout extra flat valid)
open LowestPlan.Client (initialGrid compared)
open Pages (page)

theorem orderFirst : Ready extra false (page 2) initialGrid :=
  ⟨_, .normal (i := 2) valid rfl⟩

theorem addressFirst : Ready extra true (page 0) LowestPlan.Client.split :=
  ⟨_, .lowest compared (.divide .done)⟩

-- Even a newly assembled log for the order-first result cannot
-- justify returning page two under the lowest-address policy.
theorem wrong (law : Law) (c : BitmapOps.Grid) : ¬Ready extra true (page 2) c := by
  intro ok
  obtain ⟨log, ran⟩ := (law.2 _ _ _ _).1.mp ok
  have smaller : LowestExtent.Available extra 0 0 0 :=
    ⟨Buddy.whole 0 0 0, ⟨rfl, Nat.zero_le _⟩, rfl, Nat.le_refl 0⟩
  have le := (((law.2 _ _ _ _).2 log ran).minimum rfl 0).mp smaller
  exact (by decide : ¬(page 2).start ≤ 0) le

end MVCC.Candidate.Client
