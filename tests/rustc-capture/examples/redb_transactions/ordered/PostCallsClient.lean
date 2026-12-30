-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PostCalls

namespace MVCC.PostCalls.Client

-- An error does not say which effects occurred. Registration
-- follows the second publication, and even a failed one observes
-- an id reservation. A failed barrier cannot justify that result.
theorem beforePin (law : Law) {b p ps sys stored s released}
    (ok : Bound released (.freed b p ps (.save sys true stored .lock)) s) :
    ¬Bound released (.freed b p ps (.save sys false stored .lock)) s := by
  intro wrong
  have prior := ((law _ _).2 s ok).1
  have next := ((law _ _).2 s wrong).1
  have eq := (prior.symm.trans next)
  cases eq

theorem afterPin (law : Law) (b p sys stored) :
    ∃ s, Bound [] (.freed b p [] (.save sys false stored .lock)) s ∧
      read s = some (some ⟨some .deferred, false, true, true⟩) := by
  obtain ⟨s, ok⟩ := (law [] (.freed b p [] (.save sys false stored .lock))).1
  exact ⟨s, ok, ((law _ _).2 _ ok).1⟩

end MVCC.PostCalls.Client
