-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RetryFrames

namespace MVCC.RetryFrames.Client

-- Reject an otherwise successful replay for the wrong policy, even
-- if both searches returned the same candidate.
theorem other {low t} (ran : Bound low true [] t) : ¬Bound (!low) true [] t := by
  intro second
  have eq := ran.2.symm.trans second.2
  cases b : low <;> rw [b] at eq <;> cases eq

theorem highOrder (law : Law) :
    ∃ t, Bound true true [3, 4] t ∧
      MirView.fold (step true 2) (.find [3, 4] (some (5, 6))) (t.events.filter relevant) =
        some (.done (some ⟨5, 6, 2⟩)) := by
  obtain ⟨⟨t, run⟩, check⟩ := law true true [3, 4]
  exact ⟨t, run, (check t run (some (5, 6)) 2 rfl).computed⟩

end MVCC.RetryFrames.Client
