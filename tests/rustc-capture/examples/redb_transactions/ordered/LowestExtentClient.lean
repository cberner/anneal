-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LowestExtent
import LowestPlanClient

namespace MVCC.LowestExtent.Client
open TakePlan.Client (layout extra)
open LowestPlan.Client (compared)

theorem minimum (law : Law) : ∀ x, Available extra 0 0 x :=
  fun x => ((law _ _ _ _ _ _ _ _ compared).2 rfl).1 x |>.mpr (Nat.zero_le _)

theorem sameAddress (law : Law) {r p b ts} (run : LowestPlan.Race r extra 0 0 r.top p b ts) :
    LowestPlan.index 0 p = 0 :=
  ((law layout _ _ _ _ _ _ _ compared).2 rfl).2.2 _ _ _ _ run

end MVCC.LowestExtent.Client
