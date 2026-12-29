-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PlanRead
import ForwardLaunch
import EntryPrimitiveDelete

namespace Update.Plan
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {b : Direct.Instance}

theorem selected {n k j w g i v}
    (slot : j.a.ids = [i]) (item : j.xs[i]? = some (k, v)) :
    delete fixed c k n j w g = some (removed fixed c k (n - 1) j w g i v) := by
  unfold delete
  rw [slot]
  change (j.xs[i]?.bind _) = _
  rw [item]
  simp only [Option.bind_some, ite_true]

theorem erased (law : Machine.Delete fixed c cmp pick b (Output fixed c cmp)) :
    Delete fixed c cmp pick b := by
  intro σ τ a d h t f k sum valid contract track start typed op ok
  obtain ⟨_, ret, _, _⟩ := Direct.Primitive.deleteEnsures (f.input c cmp) pick
    d a.initial c h t.root k true _ ok
  have success : Direct.Primitive.Success op := (ret _).mpr trivial
  obtain ⟨j, w, g, q, result, sub, top, log, cut, launch⟩ :=
    law τ a.db a.before d contract track h t f k sum start typed success
  obtain ⟨i, v, slot, item, es, ds, effect⟩ := cut
  let plan := removed fixed c k (t.rows.length - 1) j w g i v
  have chosen : delete fixed c k t.rows.length j w g = some plan :=
    selected slot item
  have same : q = plan.q := Schedule.eq_of_fields es ds log effect sub top
  subst q
  have checked := (result (fun z =>
    (delete fixed c k t.rows.length z.1 z.2.1 z.2.2).map
      (a.cutting fixed c b (cell t sum) k) = some true)).mp ok
  change (delete fixed c k t.rows.length j w g).map _ = _ at checked
  rw [chosen] at checked
  have ran := Trial.executed (a := a) (w := plan) valid rfl launch
    (Option.some.inj checked)
  refine ⟨j, w, g, plan, result, chosen, ran.map ?_⟩
  intro out observed
  obtain ⟨⟨saved, head, proof, release, all⟩, read⟩ := observed
  obtain ⟨i, v, slot, item, old, delivered, _⟩ := proof
  have due := read.2.2.2 c j.a.p j.a.page i v (Guard.source j) delivered
  obtain ⟨after, drop⟩ := release
  have size := measured (all after drop).2.2.2
  rw [old] at saved
  exact ⟨i, v, slot, item, old, Trial.seen read saved head size due,
    ⟨after, drop⟩, all⟩

end Update.Plan
