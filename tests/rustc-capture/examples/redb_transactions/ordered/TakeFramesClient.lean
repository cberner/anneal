-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TakeFrames
import TakePlanClient

namespace MVCC.TakeFrames.Client
open BitmapOps TakePlan.Client

-- A fresh stack cannot claim a recursive split when the current
-- order already has a free page.
theorem priority (plan : TakePlan.Law) (law : Law) (log : Log)
    (ok : Bound layout extra 0 0 log) :
    execute extra 0 log.levels log.steps =
      some (BitmapOps.put extra ⟨0, 2, 0⟩ true, some 2) := by
  have result := (law _ _ _ _).2 log ok
  have agreed := (plan layout extra 0 0 flat valid).2.2 _ ok.1
  rw [result.2.2, agreed]
  rfl

theorem truncated : ¬Bound layout extra 0 0 ⟨flat, []⟩ := fun ok => ok.2

end MVCC.TakeFrames.Client
