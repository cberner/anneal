-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ForwardLaunch
import ForwardMapSpec
import ServiceRunSpec
import UpdateFeed

namespace Update.Machine
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog

variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {ins del : Direct.Instance} {post : Post}

theorem removeEmpty (code : Connected fixed ins del)
    (runs : Runs fixed c cmp pick ins del post) :
    RemoveEmpty fixed c del post := by
  intro τ db x k typed
  obtain ⟨⟨v, plan⟩, all⟩ := runs.1.1.2.1 (db.read x) k typed
  have trace := (runs.2.2.1 k typed).1.2 v.controller plan.2.1 plan.2.2.1
  obtain ⟨ret, empty⟩ := all v plan
  refine ⟨ticket v none [] [] [], rfl, ⟨trace.1, trace.2.1, rfl, rfl⟩,
    launch (code.2 c absent k) plan ?_⟩
  intro y r paid actual
  have same := idle paid
  subst y
  exact ⟨rfl, actualAbsent actual ret fixed _, actualCell actual ret, empty⟩

theorem create (code : Connected fixed ins del)
    (runs : Runs fixed c cmp pick ins del post) :
    Create fixed c ins post := by
  intro τ db x d contract live p buf k v start input slot
  obtain ⟨⟨⟨visit, _⟩, plan, _⟩, all⟩ :=
    (runs.1.1.2.2 τ db x d contract live).1 p buf k v start input slot
  have seen := ((runs.2.1 τ db x d contract live).1 p buf k v start input slot).1
  have trace := seen.2 visit.controller plan.2.1 plan.2.2.1
  refine ⟨ticket visit none [] [] [Grow.singleton p buf k v], rfl, rfl,
    ⟨trace.1, trace.2.1, rfl, rfl⟩,
    launch (code.1 c absent k v) plan ?_⟩
  intro y r paid actual
  obtain ⟨ret, done⟩ := all (visit, y) ⟨plan, paid⟩
  exact ⟨actualAbsent actual ret fixed _, actualCell actual ret, done⟩

theorem miss (code : Connected fixed ins del)
    (runs : Runs fixed c cmp pick ins del post) :
    Miss fixed c cmp del post := by
  intro τ db x d contract live h t f k sum start typed gone n before
  obtain ⟨path, found, first, _, _, ⟨⟨visit, z⟩, plan, run⟩, all⟩ :=
    runs.1.2.2.2.2.2 τ db x d contract live h t f k sum start typed gone
  obtain ⟨w, returned, opened, _, sought⟩ :=
    Direct.Primitive.ofMiss _ _ _ _ _ _ _ ((found (fun _ => True)).mpr True.intro)
  have same : path = w := (found (fun x => x = w)).mp ((returned _).mpr rfl)
  subst w
  have seen := ((runs.2.2.2 τ db x d contract live).1 h t path k sum start typed
    first opened (Feed.sampled sought)).1
  have answer := (all (visit, z) ⟨plan, run⟩).1.1
  have got := plan.2.2.1
  change visit.reply = _ at answer
  rw [answer] at got
  have trace := seen.2 visit.controller plan.2.1 got
  have head : (Call.deleteMethod fixed c path k sum.toNat n).before = before := by
    unfold before Call.deleteMethod
    rw [first]
    rfl
  have executed := plan
  unfold Call.deleteMethod at executed
  rw [first] at executed
  refine ⟨path, ticket visit none [] [] [], found, first, rfl,
    ⟨trace.1, trace.2.1, rfl, rfl⟩, launch (code.2 c before k) executed ?_⟩
  intro y r paid actual
  obtain ⟨ret, done⟩ := all (visit, y) ⟨plan, paid⟩
  rw [first] at done
  exact ⟨idle paid, actualAbsent actual ret fixed _,
    (actualCell actual ret).trans (congrArg some head), done⟩

end Update.Machine
