-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LowestFrames
import LowestPlanClient

namespace MVCC.LowestFrames.Client
open LowestPlan.Client
open TakePlan.Client (layout extra)
open Pages (page)

theorem onGrid (law : Law) :
    ∃ log, Bound layout 0 tries 1 log ∧
      LowestLoop.Bound [.improve, .miss] 1 log.main ∧
      MirView.fold step (restored, Buddy.whole 0 0 0) log.main.events =
        some (LowestPlan.Client.split, page 0) ∧
      rounds (action layout 0) tries log.trials := by
  obtain ⟨⟨log, ok⟩, all⟩ := law layout extra (page 0) (Buddy.whole 0 0 0)
    restored tries LowestPlan.Client.split compared (.divide .done)
  exact ⟨log, ok, ok.1, (all log ok).split.1, (all log ok).trials⟩

theorem missing :
    ¬ rounds (check layout 0) tries [] := by
  intro absent
  exact absent

end MVCC.LowestFrames.Client
