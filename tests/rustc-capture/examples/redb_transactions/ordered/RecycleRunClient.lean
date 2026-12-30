-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RecycleRun
import DeviceCallClient

namespace MVCC.RecycleRun.Client
open AllocCells DeviceCall

def layout : Geometry := ⟨64, 320, 64⟩

theorem size : Fits layout 0 :=
  ⟨by unfold M1.Page.valid; decide, by unfold Buddy.Fits; decide, by decide⟩

-- Joining twice raises the hint to order two. Invalidating four
-- pages or publishing the original order would both be wrong.
theorem joined (law : Law) (M) (i : Invocation M State)
    (ran : Started (request layout 0 2) i) :
    let xs := (i.view.read i.input.after).effects
    xs.take 3 = [.unlock, .cancel 128 64, .invalidate 128 64] ∧
      xs.take 3 ≠ [.unlock, .cancel 128 256, .invalidate 128 256] ∧
      ¬Started (request layout 0 0) i := by
  have out := (DeviceCall.Client.outcome (law _ _ size 2).helper ran).1
  refine ⟨congrArg (List.take 3) out, ?_, ?_⟩
  · intro other
    cases (congrArg (List.take 3) out).symm.trans other
  · intro bad
    cases out.symm.trans (DeviceCall.Client.outcome (law _ _ size 0).helper bad).1

end MVCC.RecycleRun.Client
