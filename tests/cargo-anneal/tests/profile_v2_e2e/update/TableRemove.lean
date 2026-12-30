-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableAbsent
import PlanErase
import FinisherPlan

namespace Update.Table
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {db : Direct.Backend τ} {ins del : Direct.Instance} {f : Feed.Supply}
    {x : τ} {d : Directory} {sum : BitVec 128} {h : Nat} {t : View}
    {k v : Bytes}

theorem remove (feed : Feed.Removes fixed c cmp pick del (Output fixed c cmp))
    (law : Machine.Delete fixed c cmp pick del (Output fixed c cmp))
    (contract : db.Contract c) (ok : Ready db c ⟨x, d, h, some t, sum⟩)
    (typed : Point.typed fixed k) (hit : lookup k t.rows ≠ none)
    (room : Feed.reserveDelete f pick d (db.read x) c cmp h t.root k) :
    Executes fixed c cmp pick ins del db ⟨x, d, h, some t, sum⟩ f k none := by
  obtain ⟨base, limits⟩ := ok.start rfl
  obtain ⟨job, path, grant, route, rootPage, ready, obs⟩ :=
    feed τ db x d contract ok.live h t f k sum base typed limits hit room
  obtain ⟨j, w, g, q, ret, sub, top, log, cut, launch⟩ :=
    law τ db x d contract ok.live h t f k sum base typed (succeeded route)
  obtain ⟨rfl, pair⟩ := Prod.mk.inj (unique ret route)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
  obtain ⟨index, value, pos, pair, es, ds, effect⟩ := cut
  let plan := Plan.removed fixed c k (t.rows.length - 1) j w g index value
  have chosen : Plan.delete fixed c k t.rows.length j w g = some plan :=
    Plan.selected pos pair
  have same : q = plan.q := Schedule.eq_of_fields es ds log effect sub top
  subst q
  have complete := Publications.removed fixed c k (t.rows.length - 1) j w g index value
  have prepared : Prepared fixed c cmp pick db ⟨x, d, h, some t, sum⟩ f k none plan.q := by
    intro tree start _ _
    cases start
    refine ⟨j, w, g, ret, ?_⟩
    rw [header]
    have stored := Descent.Finisher.prepared (i := index) (v := value) obs
    have eq : (Call.deleteMethod fixed c (w.up j).t k sum.toNat t.rows.length).before =
        Plan.cell t sum := by
      change present (TreeFlow.header (w.up j).t.p sum.toNat t.rows.length) = _
      rw [rootPage]
      rfl
    dsimp only at stored
    rw [eq] at stored
    exact stored
  refine withReturns (w := plan) complete True.intro
    (by rw [WorkerPlan, header]; exact onCode launch)
    (Descent.removed ret obs pos pair) prepared ?_ ?_
  · intro post
    have reply := ret (fun z => ∃ work, Plan.delete fixed c k t.rows.length
      z.1 z.2.1 z.2.2 = some work ∧ post work)
    constructor
    · rintro (miss | got)
      · exact False.elim (exclusive miss (succeeded ret))
      obtain ⟨work, eq, good⟩ := reply.mp got
      cases Option.some.inj (chosen.symm.trans eq)
      exact good
    · intro good
      exact Or.inr (reply.mpr ⟨plan, chosen, good⟩)
  intro σ i start installed boot boundary localABI out raw
  rw [AtEntry, header] at localABI
  obtain ⟨written, ⟨saved, head, old, progress, finish⟩, observe⟩ :=
    ServiceCall.finished (i := i) launch installed boot boundary localABI raw
  obtain ⟨idx, val, slot, item, found, delivered, drops⟩ := old
  have due := observe.2.2.2 c j.a.p j.a.page idx val (Guard.source j) delivered
  obtain ⟨charge, release⟩ :=
    obligation slot item progress (fun y drop => (finish y drop).2.2.1)
  have closing := removedDrop slot item delivered due drops progress release
    (fun y drop => ⟨(finish y drop).1, (finish y drop).2.2.1⟩)
  have prior : lookup k (rows (some t)) = lookup k t.rows := by rw [singleton]
  rw [← prior] at saved finish
  rw [← found, ← prior] at charge closing
  refine completed contract ok written observe saved head due charge ready ?_ closing ?_
  · obtain ⟨after, drop⟩ := progress
    exact ⟨after, (release _).mpr drop⟩
  · intro after drop
    obtain ⟨run, _, _, result⟩ := finish after ((release _).mp drop)
    exact ⟨run, result⟩

end Update.Table
