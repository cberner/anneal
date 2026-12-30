-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimTurns

namespace MVCC.TrimTurns.Client
open TypedCalls MirEvidenceTrimMir

-- Remove a whole trailing region then trim one more partial region.
-- A first-iteration return cannot certify this forced call.
def twice := Loop.more false .all (.more true (.part false true) .empty)

theorem shrank (law : Law) :
    ∃ t, Uses body_shrink (path twice) t ∧ t.state 0 = result true ∧
      ¬Uses body_shrink (path (.done false .all)) t := by
  obtain ⟨t, run⟩ := (law twice).1
  refine ⟨t, run, ((law _).2 t run).2, ?_⟩
  intro early
  have conflict : path twice = path (.done false .all) := run.2.symm.trans early.2
  cases conflict

end MVCC.TrimTurns.Client
