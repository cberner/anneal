-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ObservedEditSpec
import ObservedCall
import EntryDriven
import EntryReplayWrite
import PublishDelete
import PublishRoot

namespace Update.Call
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog
open TreeFlow.Rebuild (Grant)

variable {fixed : Bool} {b : Direct.Instance} {c : Config} {t : Driver.Search}
  {k : Bytes} {n sum : Nat} {res guard cell : Data}

private theorem supplied {ps rs route} {j : RemovePath.Job}
    {path : Direct.Cuts.Path}
    (cost : Publish.Accounts (!fixed) c k guard t rs j path route)
    (key : Point.typed fixed k)
    (issued : Frame.CutCalls (!fixed) true c k guard t ps)
    (stack : Frame.Answers ps (Guard.reply res guard))
    (seen : Guard.ReturnedFrom fixed b c t k sum n res cell guard) :
    Enabled (deleting fixed b c route k sum n guard cell rs)
      (fun x => (deleteMethod fixed c t k sum n).returns x (Guard.reply res guard)
        (success (present guard)) (present guard) cell) := by
  let m := deleteMethod fixed c t k sum n
  obtain ⟨inner, outer⟩ := (Public.controllers fixed c).2 m.before cell _ (present guard) key
  have input : Enabled (fun p : Data × List Data =>
      Publish.charged (!fixed) c k guard route (p.1 :: p.2) rs)
      (fun p => p.1 = Guard.reply res guard) := by
    obtain ⟨⟨p, ok⟩, all⟩ := replies issued stack
    exact ⟨⟨p, (cost.charges _ issued _ rs).1.mpr ⟨ok, rfl⟩⟩,
      fun p h => all p ((cost.charges _ issued _ rs).1.mp h).1⟩
  have eq : deleteMethod fixed c route.search k sum n = m := by
    unfold deleteMethod
    rw [cost.page]
    rfl
  unfold deleting
  dsimp only
  rw [eq]
  have observed : Direct.Observed (!fixed) c b (Driver.initial c k true m.before)
      (some cell) (deleteCalls c route.search k n (Guard.reply res guard)) []
      (success (present guard)) cell := by
    unfold deleteCalls
    rw [cost.page, cost.image]
    exact seen
  exact through (m := m)
    (stack := some (fun ys =>
      Publish.charged (!fixed) c k guard route ys rs))
    (calls := deleteCalls c route.search k n) input observed inner outer

variable {σ : Type} {a : Direct.Backend σ} {pick : Spec.Separator}
  {d : Directory} {x : σ} {v : View} {h : Nat} {j : RemovePath.Job}
  {w : Direct.Cuts.Path} {g : Grant} {checksum : BitVec 128} {post : Post}

theorem deleted (pages : PageLog.Law) (law : TreeFlow.Repair.Law)
    (input : RemovePath.Inputs j.a.c d (a.read x)) (key : Point.typed fixed k)
    (cfg : j.a.c = c) (one : j.single = true) (allow : j.allow = true)
    (allowed : w.Allowed pick j d (a.read x))
    (executed : Direct.Repair.Ascend (!fixed) j d (a.read x)
      (w.up j).t (w.up j).hs (w.up j).r (w.up j).rs (w.up j).ids)
    (room : Direct.Cuts.Space c (final d (w.up j).rs) g (w.up j).r)
    (store : Direct.Replay.Stored (!fixed) c (v.rows.length - 1) (w.up j).r g.p
      (present (header (w.up j).t.p checksum.toNat v.rows.length))
      (RemovePath.endRoot (v.rows.length - 1) (Direct.Cuts.install g (w.up j).r).1))
    (finish : Finished a fixed c b post x d h v k checksum j (w.up j)
      (Direct.Cuts.install g (w.up j).r).1 (Direct.Cuts.install g (w.up j).r).2) :
    Deleted a fixed b c pick post x d h v k checksum j w g := by
  obtain ⟨⟨z, run⟩, all⟩ := finish
  obtain ⟨got, ⟨y, free⟩, _⟩ := all z run
  obtain ⟨i, bytes, ids, get, found, _, _, ⟨ps, sent, stack⟩, seen, _⟩ := got
  let g0 := Guard.payload c j.a.p j.a.page i bytes (Guard.source j)
  let u := w.up j
  let n := v.rows.length
  let route := Publish.Route.issued j w
  have cost := (Publish.account (!fixed) pages law input cfg one allow ids allowed k g0).2
  obtain ⟨⟨visit, ran⟩, replies⟩ := supplied cost key sent stack seen
  have charges : ∀ ys rs, Publish.charged (!fixed) c k g0 route ys rs →
      ys.head? = some (Guard.reply u.r.arg g0) ∧ rs = u.rs := by
    intro ys rs actual
    obtain ⟨connected, paid⟩ := (cost.charges _ sent ys rs).1.mp actual
    exact ⟨stack.2 ys ((Frame.connected sent _).mpr connected), paid⟩
  have complete := (replies visit ran).1
  refine ⟨Direct.pull allowed, executed, i, bytes, ps, route, ids, get, sent,
    cost, fun ys rs h =>
      ⟨charges ys rs h, (cost.charges _ sent ys rs).2 h⟩, ⟨⟨u.rs, Direct.Replay.services (!fixed) c (n - 1) u.r g.p,
      (Direct.Cuts.install g u.r).2, _, visit, z, y⟩, ran, ?_, run, free⟩, ?_⟩
  · change Publish.Closed _ _ _ _ _ _ visit.reply _ _ _
    rw [complete]
    exact (Publish.closed cfg room).mpr ⟨rfl, store, rfl⟩
  rintro ⟨rs, es, suffix, cell, obs, held, after⟩ ⟨calls, written, immediate, release⟩
  obtain ⟨received, paid⟩ := charges (obs.reply :: obs.children) rs calls.1
  subst rs
  have reply : obs.reply = Guard.reply u.r.arg g0 := Option.some.inj received
  change Publish.Closed _ _ _ _ _ _ obs.reply es cell suffix at written
  rw [reply] at written
  obtain ⟨events, stored, finished⟩ := (Publish.closed cfg room).mp written
  subst suffix
  have eq := Direct.Replay.Ended.unique store stored
  change cell = _ at eq
  subst cell
  have got := replies obs calls
  obtain ⟨actual, _, ended⟩ := all held immediate
  obtain ⟨pending, _, _, _, result⟩ := ended after release
  obtain ⟨i', v', whereAt, _, old, _, _, _, _, _, read, value, drops⟩ := actual
  have saved := List.cons.inj (whereAt.symm.trans ids)
  cases saved.1
  cases Option.some.inj (old.symm.trans found)
  refine ⟨rfl, events, rfl, rfl, found, got, ?_, drops, pending, result⟩
  have returned := got.2.2.2.2.2.2.2.2
  change Reads fixed _ obs.outer.value _
  rw [found]
  exact ⟨_, returned, read, value⟩

end Update.Call
