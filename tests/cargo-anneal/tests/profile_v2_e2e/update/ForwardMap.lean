-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ForwardEmpty
import UpdateFeed
import GuardInsert
import ObservedInsert

namespace Update.Machine
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog

variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {ins del : Direct.Instance} {post : Post}

private theorem delivered {x : Call.Visit} {r : Result} {g : Data}
    (actual : Actual x r) (seen : x.outer.value = success (present g)) :
    r.Delivers g := by
  have ok := actual.1
  rw [seen] at ok
  unfold answer at ok
  split at ok
  · cases ok
  · rename_i raw result
    cases read : r.decode raw with
    | none => rw [read] at ok; cases ok
    | some val =>
      rw [read] at ok
      have eq : val = g := by cases ok; rfl
      exact ⟨raw, result, read.trans (congrArg some eq)⟩
  · cases ok

private theorem insertTrace {b : Direct.Instance} {w : Direct.Reads.Path}
    {g : Rebuild.Grant} {n : Nat} {old : Option Bytes}
    {v : Call.Visit} {d s ps}
    (seen : Guard.Received fixed b d s w (w.up.install g).1 n old)
    (ran : Call.inserting fixed b n w.up.a g.p ps v)
    (reply : v.reply = success (Call.response w old).arg) :
    let es := Direct.topCalls { w.up.a with n := n }
      (Call.response w old) (w.up.install g).1
    v.controller.events = es.1 ∧ v.controller.drops = es.2 := by
  let r := Call.response w old
  have side : r.sibling = w.up.r.sibling := by cases old <;> rfl
  have left : r.left = w.up.r.left := by cases old <;> rfl
  have raised : Direct.Raised (!fixed) b { w.up.a with n := n }
      r (w.up.install g).1 := by
    cases old <;> exact seen.2.2.1
  have accepted := ran.2.2.1
  rw [reply, Call.contactsOf (u := w.up) (g := g) _ rfl side left] at accepted
  have trace := raised.2 _ ran.2.1 accepted
  exact ⟨trace.1, trace.2.1⟩

-- First derive the child replies and the schedule from the primitive
-- feed. Apply the value theorem again to the actual machine's held
-- image, even when that image has private state of its own.
theorem insert (code : Connected fixed ins del)
    (runs : Runs fixed c cmp pick ins del post) :
    Insert fixed c cmp pick ins post := by
  intro τ db x d contract live h t f sum k v start op success
  obtain ⟨w, g, ret, allowed, space, cfg, root, right, key, val, check, _⟩ :=
    Direct.Primitive.ofInsert _ _ _ _ _ _ _ _ _ _ success
  obtain ⟨_, _, _, _, _, ⟨i, ran⟩, all⟩ :=
    (runs.1.1.2.2 τ db x d contract live).2.1 h t w g start cfg root right allowed space
  have req := (all i ran).1
  have slot := (all i ran).2.2.1
  rw [key] at slot
  have seen := ((runs.2.1 τ db x d contract live).2 h t w g
    start cfg root right allowed space).2.2.1
  have trace := insertTrace seen ran.1 (all i ran).2.1.1
  rw [key] at trace
  have executed := ran.1
  unfold Call.inserting Call.insertMethod at executed
  rw [cfg, root, check, key, val] at executed
  refine ⟨w, g, ticket i.visit none [] w.up.rs (w.up.install g).2, ret, key, val,
    slot, rfl, rfl,
    ⟨trace.1, trace.2, rfl, rfl⟩, launch (code.1 c _ k v) executed ?_⟩
  intro y r paid actual
  rw [← req] at paid
  obtain ⟨_, returned, _, read, changed⟩ :=
    all ⟨i.visit, i.requests, y⟩ ⟨ran.1, ran.2.1, paid⟩
  rw [key] at read
  rw [key, val] at changed
  refine ⟨actualRead actual read, actualCell actual returned, ?_, changed⟩
  intro prior hit
  have seen := returned.2.2.2.2.2.2.2.2
  rw [key, hit] at seen
  have plain := Guard.passive w.tip.own w.base.2
  exact ⟨delivered actual seen, Guard.quiet _ _ _ _ _ _ _ plain, plain⟩

-- The writer alone cannot observe a delayed erase. Transfer the
-- release rule to each held image reached by this particular trace.
theorem delete (code : Connected fixed ins del)
    (runs : Runs fixed c cmp pick ins del post) :
    Delete fixed c cmp pick del post := by
  intro τ db x d contract live h t f k sum start typed op success
  obtain ⟨j, w, g, ret, allowed, space, cfg, root, single, ok, _, _, seek⟩ :=
    Direct.Primitive.ofDelete _ _ _ _ _ _ _ _ _ success
  have probed := Feed.sampled seek
  have deleted := (runs.1.1.2.2 τ db x d contract live).2.2.2 h t j w g sum k
    start typed cfg root single ok probed allowed space
  obtain ⟨i, v, _, route, selected⟩ := deleted.2.2
  have slot := selected.1
  have item := selected.2.1
  have recorded := selected.2.2.2
  have accounts := recorded.1
  obtain ⟨r, ran⟩ := recorded.2.2.1
  have all := recorded.2.2.2
  have done := all r ran
  have changes := done.1
  have events := done.2.1
  have suffix := done.2.2.1
  have guard := done.2.2.2
  have cell := guard.1
  have old := guard.2.1
  have result := guard.2.2.1
  have ready := (runs.2.2.2 τ db x d contract live).2 h t j w g sum k
    start typed cfg root single ok probed allowed space
  have executed := ran.1
  unfold Call.deleting Call.deleteMethod at executed
  rw [accounts.page, root] at executed
  let requests := r.changes ++ r.suffix
  have eq : requests = (w.up j).rs ++ (Direct.Cuts.install g (w.up j).r).2 := by
    unfold requests
    rw [changes, suffix]
  refine ⟨j, w, g, ticket r.visit (some r.cell) r.events (w.up j).rs
      (Direct.Cuts.install g (w.up j).r).2, ret, rfl, rfl, events, ?_,
    launch (code.2 c _ k) executed ?_⟩
  · have paid : Direct.Run db c x requests r.held := ran.2.2.1
    obtain ⟨i', v', ids, _, hit, _, _, _, seen, _⟩ :=
      (ready.2 r.held (eq ▸ paid)).1
    cases (List.cons.inj (ids.symm.trans slot)).1
    cases Option.some.inj (hit.symm.trans old)
    have accepted := ran.1.2.2.1
    rw [result.1, cell, Call.deleteCalls, accounts.page, accounts.image] at accepted
    have reached := ran.1.2.1
    unfold Call.deleteMethod at reached
    rw [accounts.page] at reached
    have trace := seen.2 _ reached accepted
    exact ⟨_, _, slot, item, trace.1, trace.2.1, congrArg some cell⟩
  intro held out paid actual
  have writes : Direct.Run db c x requests held := eq.symm ▸ paid
  obtain ⟨_, ⟨after, release⟩, settle⟩ := ready.2 held (eq ▸ writes)
  have forAll := fun y (drop : Direct.Release db c held j y) =>
    all { r with held := held, after := y } ⟨ran.1, ran.2.1, writes, drop⟩
  have reply := (forAll after release).2.2.2.2
  have returned := reply.2.1
  refine ⟨actualRead actual reply.2.2.1, actualCell actual returned,
    ?_, ⟨after, release⟩, ?_⟩
  · exact ⟨i, v, slot, item, reply.1,
      delivered actual returned.2.2.2.2.2.2.2.2, reply.2.2.2.1⟩
  · intro y drop
    obtain ⟨last, changed⟩ := (forAll y drop).2.2.2.2.2.2.2.2
    obtain ⟨_, _, now, later, _⟩ := settle y drop
    exact ⟨last, now, later, changed⟩

theorem forward (code : Connected fixed ins del)
    (runs : Runs fixed c cmp pick ins del post) :
    Forward fixed c cmp pick ins del post :=
  ⟨removeEmpty code runs, create code runs, miss code runs,
    insert code runs, delete code runs⟩

end Update.Machine
