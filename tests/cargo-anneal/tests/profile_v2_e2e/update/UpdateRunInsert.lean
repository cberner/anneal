-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardReceive
import UpdateInsert
import EntryRelease

namespace Update
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog

variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Spec.Separator}
  {b : Direct.Instance} {post : Post}

private theorem priorOfSaved {r : Result} {old : Option Bytes}
    (savedEq : r.saved = saved old) (inserted : r.inserted = guard 0) :
    Prior r old := by
  refine ⟨inserted, ?_⟩
  unfold Result.saved saved at savedEq
  cases prev : r.old <;> rw [prev] at savedEq <;> cases old <;>
    cases savedEq <;> rfl

theorem runsInsert (types : fixed = true → Point.Types fixed c)
    (order : KeyOrder c cmp) (pages : PageLog.Law)
    (code : b.code = Direct.Calls.insertCode)
    (law : InsertLaw fixed c cmp pick b) (runs : Direct.Inserted (!fixed) b c pick)
    (read : ∀ s h t k new old db root n,
      Output fixed c cmp s h t k new old db root n → post s h t k new old db root n) :
    RunsInsert fixed c cmp pick b post := by
  intro σ a x d contract live
  obtain ⟨create, put⟩ := runs σ a x d contract live
  constructor
  · intro q buf k v input legal space
    obtain ⟨_, _, _, outer, backed⟩ := law.1 d (a.read x) q buf k v input legal space
    have wrote := backed.written contract rfl live
    refine ⟨(create q buf k v input legal space).1, outer, wrote.1, ?_⟩
    intro y run
    obtain ⟨tracked, output⟩ := wrote.2 y run
    exact ⟨tracked, read _ _ _ _ _ _ _ _ _ output⟩
  · intro h t w g u base cfg top right answers space root old n
    obtain ⟨plan, grant, _, _, _, _, _, leaf, raised, _⟩ :=
      put h t w g base cfg top right answers space
    obtain ⟨_, path, _, _, _, wrote, savedEq, inserted, _, _, backed⟩ :=
      law.2 d (a.read x) h t u.a u.r u.rs u.ids root.1 root.2 base cfg top plan grant
    have ok : Input u.a.c u.a.k u.a.v := inputOfPut plan
    rw [cfg] at ok
    have finished := backed.written contract rfl live
    refine ⟨path, leaf, ?_, finished.1, ?_⟩
    · exact Guard.receive types order pages base cfg top right answers grant code
        (typed (fun h => (types h).1) ok.1) (typed (fun h => (types h).2) ok.2.1)
        (priorOfSaved savedEq inserted) wrote raised.1
    · intro y run
      obtain ⟨tracked, output⟩ := finished.2 y run
      exact ⟨tracked, read _ _ _ _ _ _ _ _ _ output⟩

end Update
