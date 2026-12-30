-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RollFrames

namespace MVCC.RollFrames.Client

-- Each page takes seven blocks. The uninterrupted call for this
-- schedule crosses a replay chunk, even before dropping the iterator.
theorem long (law : Law) :
    ∃ t, Bound (List.range 80) t ∧ (t.events.filter relevant).length = 80 := by
  obtain ⟨t, ok⟩ := (law (List.range 80)).1
  refine ⟨t, ok, ?_⟩
  rw [((law _).2 t ok).frees, List.length_map, List.length_range]

theorem missing (law : Law) {p ps t} (used : Bound (p :: ps) t) : ¬Bound ps t := by
  intro short
  have conflict := ((law _).2 t used).frees.symm.trans ((law _).2 t short).frees
  have length := congrArg List.length conflict
  rw [List.length_map, List.length_map, List.length_cons] at length
  exact Nat.succ_ne_self _ length

end MVCC.RollFrames.Client
