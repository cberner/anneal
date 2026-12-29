-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PlanEmpty
import FeedPosition
import FeedObserved

namespace Update.Plan
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (fetch)

variable {fixed : Bool} {c : Config} {cmp : Compare} {b : Direct.Instance}

-- The feed reads actual page bytes. Its selected branch preserves the
-- lookup and at the leaf its miss answer rules out an equal key. The
-- continuation is arbitrary, including a check of the entire call.
private theorem absentAt {d s h t k} {f : Feed.Supply} {post}
    (order : KeyOrder c cmp) (data : Present c s d) (image : Image c d h t)
    (ok : Direct.Primitive.miss (f.input c cmp) d s c h t.root k post) :
    lookup k t.rows = none := by
  induction h generalizing t post with
  | zero =>
    obtain ⟨page, i, hit, read, loc, seek, _, old⟩ :=
      Feed.leafSlot order data image f k
    rw [Direct.Primitive.miss, read, fetch, loc, fetch, seek, fetch] at ok
    have absent : hit = false := ok.1.1
    rw [old, absent]
    rfl
  | succ h ih =>
    obtain ⟨page, ps, ks, i, hit, child, read, loc, seek, _, slot,
      sub, _, old⟩ := Feed.branchSlot order data image f k
    rw [Direct.Primitive.miss, read, fetch, loc, fetch, seek, fetch] at ok
    dsimp only at ok
    rw [slot, fetch, Direct.Primitive.nextWith] at ok
    exact old.trans (ih sub ok)

theorem miss (order : KeyOrder c cmp)
    (law : Machine.Miss fixed c cmp b (Output fixed c cmp)) :
    Miss fixed c cmp b := by
  intro σ τ a d h t f k sum valid contract track start typed op ok
  have absent := absentAt (f := f) order start.1.2.2 start.image ok
  obtain ⟨p, q, ret, _, noWrites, calls, launch⟩ :=
    law τ a.db a.before d contract track h t f k sum start typed absent
  cases straight noWrites calls
  have checked := (ret (fun path =>
    a.cutting fixed c b (cell t sum) k (missed c k path) = true)).mp ok
  have ran := Trial.executed (a := a) (w := missed c k p) valid rfl launch checked
  refine ⟨p, ret, absent, ran.map ?_⟩
  intro out observed
  obtain ⟨⟨held, saved, head, map⟩, read⟩ := observed
  exact ⟨held, Trial.seen read saved head rfl (read.2.2.1 saved), map⟩

end Update.Plan
