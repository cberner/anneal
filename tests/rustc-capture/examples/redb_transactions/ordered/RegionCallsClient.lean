-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RegionCalls
import RegionScanClient

namespace MVCC.RegionCalls.Client
open BitmapPool.Client (full)
open RegionScan.Client (single stale retry)

theorem searched (law : Law) (low : Bool) :
    ∃ log, Bound full low 0 none ⟨single 3, [stale], []⟩ log ∧
      RetryFrames.Seen low [3] none 0 log.retry ∧
      ∀ z, TakePlan.Full full z 0 := by
  obtain ⟨log, run⟩ := (law _ low _ none _).1.mp retry
  have result := (law _ _ _ _ _).2 log run
  exact ⟨log, run, result.parent, result.checked.excluded⟩

theorem missing (low : Bool) (t u) :
    ¬Bound full low 0 none ⟨single 3, [stale], []⟩ ⟨t, [], u⟩ :=
  fun run => run.2.2

end MVCC.RegionCalls.Client
