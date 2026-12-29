-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardRelease
import UpdateProbe
import UpdateDeletePath
import EntryCuts
import EntryPath

namespace Update
open Spec Dispatch TreeFlow TreeEdit PageLog

variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Spec.Separator}
  {b : Direct.Instance} {post : Post}

theorem runsDelete (order : KeyOrder c cmp)
    (code : b.code = Direct.Calls.deleteCode) (keep : TreeCheck.Preserve c pick)
    (law : DeleteLaw fixed c cmp pick b) (runs : Direct.Deleted (!fixed) b c pick)
    (read : ∀ s h t k new old db root n,
      Output fixed c cmp s h t k new old db root n → post s h t k new old db root n) :
    RunsDelete fixed c cmp pick b post := by
  constructor
  · intro k typed
    obtain ⟨_, _, _, outer, result⟩ := law.1 k typed
    exact ⟨runs.1 k true, outer, fun s => read _ _ _ _ _ _ _ _ _ (result s)⟩
  intro σ a x d contract live
  obtain ⟨miss, remove⟩ := runs.2 σ a x d contract live
  constructor
  · intro h v t k sum base typed root opened sample n old
    have look := (probes order _ _ _ _ _ _ _ base root opened).mp sample
    obtain ⟨_, _, _, _, _, outer, result⟩ :=
      law.2.1 d (a.read x) h v t k sum base typed root opened look
    obtain ⟨observed, wrote⟩ := miss h v t k true sum.toNat base root opened
    obtain ⟨_, _, searched, _⟩ := observed.2.1
    obtain ⟨walk, _, oldRoot⟩ := Direct.Path.descend (!fixed) t opened searched.1
    have frames := Frame.missed walk
    rw [oldRoot rfl] at frames
    refine ⟨observed.1, outer, frames, wrote.1, ?_⟩
    intro y run
    cases run
    exact ⟨live, read _ _ _ _ _ _ _ _ _ result⟩
  · intro h v j w g sum k u base typed cfg top one allow sample localReads space
      root
    unfold Finished
    intro before old n cell
    have erase := (Direct.Cuts.Path.checked localReads).2
    have grant := Direct.Cuts.installed space
    have checked := (keep.2.2.2 j d (a.read x) h v u.t u.hs u.r u.rs u.ids
      sum.toNat root.1 root.2 base cfg top (small base) erase grant).1
    have seen := (checked.2.2.2.2.2.2.2.2 one).1
    have look := (probes order _ _ _ _ _ _ _ base top seen).mp sample
    have slot := selected order base.1.2.2 one erase look
    obtain ⟨actual, install, _, _, progress, guard⟩ :=
      remove h v j w g sum.toNat k base cfg top (small base) one slot localReads space
    obtain ⟨_, _, _, _, _, _, _, _, _, _, valid, _, backed⟩ :=
      law.2.2 j d (a.read x) h v u.t u.hs u.r u.rs u.ids sum root.1 root.2 k
        base typed cfg top one allow look actual install
    have finished := backed.written contract rfl live
    refine ⟨progress, ?_⟩
    intro z first
    obtain ⟨_, ready, next, publish⟩ := guard z first
    refine ⟨?_, next, ?_⟩
    · obtain ⟨y, step⟩ := next
      have completed := (publish y step).2.1
      have deleted := (finished.2 y completed).2.2.1 code keep
      exact Guard.held actual deleted ready
    · intro y step
      obtain ⟨last, all, tracked, _⟩ := publish y step
      obtain ⟨_, published, _, output⟩ := finished.2 y all
      obtain ⟨now, later⟩ := Guard.released contract live first step valid published
      exact ⟨last, tracked, now, later, read _ _ _ _ _ _ _ _ _ output⟩

end Update
