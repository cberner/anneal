-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimBatch
import TrimWithdrawClient
import RegionLimitsClient

namespace MVCC.TrimBatch.Client
open FileSpace TrimWithdraw.Client MergePlan.Client

-- Split [2,4) when reserving page 2, then set the surviving bit.
-- Keeping the second page free would reuse the first worker's grid.
def finalBits := BitmapOps.put (halve fourth) fourth true

theorem pair (law : Law) : ∃ records,
    Script ⟨4, 4, 2⟩ 0 2 4 both records finalBits ∧
    ¬Script ⟨4, 4, 2⟩ 0 2 4 both records (halve fourth) := by
  have walk : Remove 0 2 4 both finalBits :=
    .more (p := third) rfl (.split rfl (.mark rfl))
      (.more (p := fourth) rfl (.mark rfl) .endAt)
  obtain ⟨_, replay⟩ := (law.1 _ _ _ _ _ _ RegionLimits.Client.full.free).mp walk
  refine ⟨_, replay, fun shorter => ?_⟩
  have same := law.2.1 _ _ _ _ _ _ _ _ replay shorter
  have equal := congrArg (fun x => BitmapOps.used x fourth) same
  cases equal

end MVCC.TrimBatch.Client
