-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FeedObservedSpec
import FeedShrink
import UpdateFeed
import ReachNext
import EntryCuts
import EntryReads
import UpdateDeletePath

namespace Update.Feed
open Spec TreeFlow TreeEdit

-- Construct the path from the input page images. Keep the resulting
-- frame execution intact, so no predicted reply or write prefix is
-- needed to apply its universal clause to a recorded invocation.
theorem observed {fixed c cmp pick ins del post} (order : KeyOrder c cmp)
    (pages : PageLog.Law) (keep : TreeCheck.Preserve c pick)
    (seen : Call.Coverage fixed c cmp pick ins del post) :
    Observed fixed c cmp pick ins del post := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ a x d contract live h v f sum k value base limits size room
    obtain ⟨w, g, ret, allowed, space, cfg, root, right, key, val, tag, _⟩ :=
      Direct.Primitive.ofInsert _ _ _ _ _ _ _ _ _ _ (grows order base limits size room)
    have put := (Direct.Reads.Path.checked (!fixed) pages (cfg.symm ▸ base.1) allowed).1
    rw [right] at put
    have ready := Reach.againInsert keep.2.2.1 _ _ _ _ _ _ _ _ _ _
      base limits cfg root put (Direct.Reads.Up.checked space)
    exact ⟨w, g, ret, cfg, root, tag, key, val, ready,
      (seen.2 σ a x d contract live).2.1 h v w g base cfg root right allowed space⟩
  · intro σ a x d contract live h v f k sum base typed limits found room
    obtain ⟨j, w, g, ret, allowed, space, cfg, root, single, ok, _, _, seek⟩ :=
      Direct.Primitive.ofDelete _ _ _ _ _ _ _ _ _ (shrinks order base limits found room)
    have ready := Reach.againDelete keep.2.2.2 j _ _ _ _ _ _ _ _ _ _ _
      base limits cfg root (small base) (Direct.Cuts.Path.checked allowed).2
      (Direct.Cuts.installed space)
    exact ⟨j, w, g, ret, root, ready, (seen.2 σ a x d contract live).2.2.2 h v j w g sum k
      base typed cfg root single ok (sampled seek) allowed space⟩
  · intro σ a x d contract live h v f k sum base typed absent
    obtain ⟨t, ret, opened, root, seek⟩ :=
      Direct.Primitive.ofMiss (f.input c cmp) _ _ _ _ _ _
        (misses order base.1.2.2 base.image absent)
    exact ⟨t, ret, root, (seen.2 σ a x d contract live).2.2.1 h v t k sum
      base typed root opened (sampled seek)⟩

end Update.Feed
