-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyImage

namespace MVCC.EarlyImage.Client
open EarlyCalls
open GuardOps (State)

-- The two failures are both at call block 15. Neither changing
-- the number of completed stores nor switching workers can make
-- a second explanation for a fixed invocation.
theorem sameSite (law : Law) (x : State) (q : Bool) :
    EarlyDevice.site .hold = EarlyDevice.site .firstFlush ∧
    ∃ i : Sample, Started x .immediate q 0 (.prepare .hold) i ∧
      ¬Started x .immediate q 1 (.prepare .hold) i ∧
      ¬Started x .deferred q 0 (.prepare .firstFlush) i := by
  refine ⟨rfl, ?_⟩
  obtain ⟨i, start⟩ := (law.1 x .immediate q 0 (.prepare .hold)).mpr ⟨⟨rfl, rfl⟩, rfl⟩
  have unique := (law.2 _ _ _ _ _ _ _ _ start).2
  refine ⟨i, start, fun bad => ?_, fun bad => ?_⟩
  · cases (unique _ _ _ _ bad).2.1
  · cases (unique _ _ _ _ bad).2.2

theorem noPush (x : State) (q : Bool) (i : Sample) :
    ¬Started x .deferred q 1 (.prepare .firstFlush) i := by
  intro bad
  have count : 0 = 1 := bad.count.1
  cases count

end MVCC.EarlyImage.Client
