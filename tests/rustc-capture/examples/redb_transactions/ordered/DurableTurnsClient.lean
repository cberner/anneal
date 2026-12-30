-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableTurns

namespace MVCC.DurableTurns.Client
open TypedCalls MirEvidenceCommitMir

def exampleBatch : Batch := ⟨[(2, [3, 7]), (4, [8])], [1, 9]⟩

theorem saved (law : Law) :
    ∃ t : Call, Calls exampleBatch false (some true) t ∧
      ReturnCode.inspect t.events = some ⟨some .immediate, true, false, true⟩ ∧
      ¬Uses body_durableCommit (path { exampleBatch with direct := [1] }
        .enabled false (some true)) t := by
  obtain ⟨t, run⟩ := (law exampleBatch .enabled false (some true)).1
  obtain ⟨stored, late⟩ := (law _ _ _ _).2 _ run
  refine ⟨t, stored, late, ?_⟩
  intro short
  have different : path exampleBatch .enabled false (some true) ≠
      path { exampleBatch with direct := [1] } .enabled false (some true) := by decide
  exact different (run.2.symm.trans short.2)

-- A primary disk failure does not start the drain, even if the
-- system service has already selected pages for direct release.
example : after exampleBatch true none = [] := rfl

end MVCC.DurableTurns.Client
