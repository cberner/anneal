-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineMapSpec
import MachineResult
import UpdateFeed

namespace Update.Machine
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog

variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {ins del : Direct.Instance} {post : Post}

theorem empty (code : Connected fixed ins del)
    (seen : Call.Coverage fixed c cmp pick ins del post) : Empty fixed c del post := by
  intro s k typed
  apply clients (code.2 c absent k)
  intro x r _ actual run
  obtain ⟨returned, same⟩ := (seen.1 s k typed).2 x run
  exact ⟨actualAbsent actual returned fixed s, actualCell actual returned, same⟩

theorem creates (code : Connected fixed ins del)
    (seen : Call.Coverage fixed c cmp pick ins del post) : Creates fixed c ins post := by
  intro σ a x d contract live q buf k v start input slot
  apply clients (code.1 c absent k v)
  intro visit r _ actual run after writes
  obtain ⟨returned, created⟩ :=
    ((seen.2 σ a x d contract live).1 q buf k v start input slot).2
      (visit, after) ⟨run, writes⟩
  exact ⟨actualAbsent actual returned fixed (a.read after),
    actualCell actual returned, created⟩

theorem misses (code : Connected fixed ins del)
    (seen : Call.Coverage fixed c cmp pick ins del post) : Misses fixed c cmp del post := by
  intro σ a x d contract live h v f k sum start typed op success
  obtain ⟨t, ret, opened, root, seek⟩ := Direct.Primitive.ofMiss _ _ _ _ _ _ _ success
  obtain ⟨_, _, _, all⟩ :=
    (seen.2 σ a x d contract live).2.2.1 h v t k sum
      start typed root opened (Feed.sampled seek)
  refine ⟨t, ret, root, ?_⟩
  apply clients (code.2 c _ k)
  intro visit r _ actual run after writes
  obtain ⟨returned, same⟩ := all (visit, after) ⟨run, writes⟩
  rw [root] at same
  exact ⟨actualAbsent actual returned fixed (a.read after),
    actualCell actual returned, same⟩

end Update.Machine
