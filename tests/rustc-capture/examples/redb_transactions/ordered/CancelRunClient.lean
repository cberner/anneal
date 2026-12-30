-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CancelRun

namespace MVCC.CancelRun.Client

theorem stop (failed) : (abort failed).passes := by cases failed <;> rfl

theorem poisoned (table failed) : (forced table failed).passes := by
  cases table <;> cases failed <;> rfl

theorem cleanup (completed io failed) : (dropped completed io failed).passes := by
  cases completed <;> cases io <;> cases failed <;> rfl

-- Even on a resize error the completed flag is set before drop.
-- Replacing the destructor with a second implicit abort disagrees
-- on its first switch, before any storage call.
theorem once (law : Law) {leak old ps io resize s}
    (done : Completed leak old ps ⟨.explicitAbort, io, resize⟩ s) :
    ¬ Completed leak old ps ⟨.implicitDrop, io, resize⟩
      { s with outer := s.exit } := by
  intro second
  have closed := ((law.2 _ _ _ _ _).mpr done).exit
  have started := ((law.2 _ _ _ _ _).mpr second).outer
  have clash := closed.2.symm.trans started.2
  cases io <;> cases clash

end MVCC.CancelRun.Client
