-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeferredTurns

namespace MVCC.DeferredTurns.Client
open TypedCalls MirEvidenceCommitMir

def pages : Batch := ⟨[2], [3]⟩

-- Page 2 is already queued before the table call, page 3 joins
-- during that call. Neither may be freed after an ancestor error.
theorem missed (law : Law) :
    ∃ t : Call, t.events.filter work =
      enter ++ (takeOne ++ [next 27 25]) ++ flush ++ [allocation, pin false] ∧
      Uses body_volatileCommit (path pages false .register) t := by
  obtain ⟨t, run⟩ := (law pages false .register).1
  exact ⟨t, ((law _ _ _).2 _ run).1, run⟩

theorem both (law : Law) :
    ∃ t : Call, Uses body_volatileCommit (path pages false .ok) t ∧
      ¬Uses body_volatileCommit (path ⟨[2], []⟩ false .ok) t ∧
      ¬Uses body_volatileCommit (path ⟨[], [2, 3]⟩ false .ok) t := by
  obtain ⟨t, run⟩ := (law pages false .ok).1
  refine ⟨t, run, ?_, ?_⟩
  · intro short
    have eq := run.2.symm.trans short.2
    have different : path pages false .ok ≠ path ⟨[2], []⟩ false .ok := by decide
    exact different eq
  · intro switched
    have eq := run.2.symm.trans switched.2
    have different : path pages false .ok ≠ path ⟨[], [2, 3]⟩ false .ok := by decide
    exact different eq

end MVCC.DeferredTurns.Client
