-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BitmapPoolProof
import RegionLimits
import MergePlanClient
import BitmapProof

namespace MVCC.RegionLimits.Client
open MergePlan MergePlan.Client BitmapOps

theorem full : Valid ⟨4, 4, 2⟩ both first := by
  refine ⟨by unfold Fits; decide, ?_⟩
  intro q _ unset
  rcases BitmapPool.comparePage q (Buddy.buddy (Buddy.parent first)) with high | high
  · subst q
    unfold Fits
    decide
  rcases BitmapPool.comparePage q (Buddy.buddy first) with low | low
  · subst q
    unfold Fits
    decide
  rw [both, different _ _ _ _ high, different _ _ _ _ low] at unset
  cases unset

theorem truncated : ¬Valid ⟨1, 4, 2⟩ both first := by
  intro bad
  have low : used both (Buddy.buddy first) = false := rfl
  have room := (bad.free (Buddy.buddy first) rfl low).2.2.2.2.2.2
  exact Nat.lt_irrefl 1 room

theorem tail : Valid ⟨3, 4, 2⟩ closed ⟨0, 2, 0⟩ :=
  ⟨by unfold Fits; decide, fun _ _ h => by cases h⟩

theorem stable (law : Law) (r) (ok : Valid r both first) :
    (MergePlan.free r both first).block.order = 2 := by
  rw [((law _ _ _ full).2.2.2 _ ok).1]
  rfl

end MVCC.RegionLimits.Client
