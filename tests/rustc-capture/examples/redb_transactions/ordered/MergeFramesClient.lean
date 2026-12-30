-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MergeFrames
import RegionLimitsClient

namespace MVCC.MergeFrames.Client
open MergePlan MergePlan.Client

-- The same buddy bit cannot select both the early clear and the
-- recursive call. Require all three records, including the last clear.
theorem twice (law : Law) :
    ∃ a, Bound ⟨4, 4, 2⟩ both first a ∧
      execute both first a.steps = some ((free ⟨4, 4, 2⟩ both first).grid,
        Buddy.whole 0 0 1) ∧
      ¬Bound ⟨4, 4, 2⟩ closed first a ∧
      ∀ c, ¬Bound ⟨4, 4, 2⟩ both first { a with steps := [c] } := by
  have fits := RegionLimits.Client.full
  obtain ⟨a, ok⟩ := (law.1 _ both _ fits).1
  refine ⟨a, ok, ((law.1 _ _ _ fits).2 a ok).reply, ?_, ?_⟩
  · intro other
    have busy := other.steps
    have full := ok.steps
    cases list : a.steps with
    | nil => rw [list] at full; exact full
    | cons c cs =>
      rw [list] at full busy
      cases cs with
      | nil => exact full.2
      | cons => exact busy.2
  · intro c bad
    exact bad.steps.2

-- The short header contradicts a set of free bits. Changing both
-- the trace and its reported block cannot make it admissible.
theorem truncated (a : Log) : ¬Bound ⟨1, 4, 2⟩ both first a :=
  fun run => RegionLimits.Client.truncated run.fits

theorem actualTail (law : Law) :
    ∃ a, Bound ⟨3, 4, 2⟩ closed ⟨0, 2, 0⟩ a ∧
      execute closed ⟨0, 2, 0⟩ a.steps =
        some (BitmapOps.put closed ⟨0, 2, 0⟩ false, ⟨0, 2, 0⟩) := by
  have checked := law.1 _ _ _ RegionLimits.Client.tail
  obtain ⟨a, ok⟩ := checked.1
  exact ⟨a, ok, (checked.2 _ ok).reply⟩

end MVCC.MergeFrames.Client
