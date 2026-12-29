-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ServiceRunSpec
import PublicRun
import ServiceInsert
import ServiceDelete
import EntryReplayWrite
import ObservedCoverage

namespace Update.Service
open Spec Dispatch TreeEdit TreeFlow TreeFlow.Grow PageLog

variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Spec.Separator}
  {ins del : Direct.Instance} {post : Post}

theorem cover (order : KeyOrder c cmp) (keep : TreeCheck.Preserve c pick)
    (seen : Call.Coverage fixed c cmp pick ins del post)
    (put : RunsInsert fixed c cmp pick ins post)
    (cut : RunsDelete fixed c cmp pick del post) :
    Cover fixed c cmp pick ins del post := by
  refine ⟨Public.controllers fixed c, ?_, ?_⟩
  · intro σ a x d contract live h v u t base q rs start cfg top right run root
    obtain ⟨w, legal, rfl, rfl, rfl, prior⟩ :=
      run.decode order start.1.2.2 start.image cfg top
    obtain ⟨g, room, rfl, rfl⟩ := splitRoot.grant root
    obtain ⟨path, _, returned, published⟩ :=
      (put σ a x d contract live).2 h v w g start cfg top right legal room
    rw [prior] at path returned published
    have observed := (seen.2 σ a x d contract live).2.1 h v w g
      start cfg top right legal room
    exact ⟨prior, path, returned, ⟨w, g, rfl, rfl, rfl, rfl, observed⟩, published⟩
  · intro σ a x d contract live h v k sum j u q rs start typed top run root
    obtain ⟨cfg, one, allow, sample, w, legal, rfl⟩ :=
      run.decode order start.1.2.2
    obtain ⟨g, room, rfl, rfl⟩ := collapse.grant ⟨j.a.p, []⟩ root
    have observed := (seen.2 σ a x d contract live).2.2.2 h v j w g sum k
      start typed cfg top one allow sample legal room
    refine ⟨⟨g, room, rfl, ⟨w, rfl, observed⟩, ?_⟩, (cut.2 σ a x d contract live).2 h v j w g
      sum k start typed cfg top one allow sample legal room⟩
    have store := Call.finishRoot order keep start cfg top one sample legal room sum (!fixed)
    intro after
    exact ⟨Direct.Replay.Ended.unique (store _), fun eq => eq.symm ▸ store _⟩

end Update.Service
