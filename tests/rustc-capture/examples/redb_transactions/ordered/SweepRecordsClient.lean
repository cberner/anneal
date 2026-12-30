-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepRecords

namespace MVCC.SweepRecords.Client
open Reclaim Isolation

variable {M : Type} {x : World M} {s stop b a}

theorem required (call : Bound x .deferred s stop b a) : a.callback ≠ none := by
  intro missing
  have run := call.process
  rw [missing] at run
  cases run

-- A failed system extraction has no handoff. Data callbacks can
-- already have freed pages, but the tracker still has all the hints.
theorem interrupted (law : Law) {n} (run : Bound x .deferred s (some n) b a) :
    b.processed = [] ∧ ∃ t, a.callback = some t ∧
      ProcessFrames.Seen s.pending (lo x) (hi x .deferred) (rows x a.data) t := by
  have seen := ((law M x s b).1 _ _).2 _ run
  obtain ⟨_, _, _, _, _, eq⟩ := seen.scheduled
  have calls := seen.process
  refine ⟨congrArg Flush.processed eq, ?_⟩
  cases tag : a.callback with
  | none => exact False.elim (required run tag)
  | some t => rw [tag] at calls; exact ⟨t, rfl, calls⟩

end MVCC.SweepRecords.Client
