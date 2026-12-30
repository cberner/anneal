-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableChoice
import TableEmpty
import DescentDelete
import UpdateBuild

namespace Update.Table
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {db : Direct.Backend τ} {ins del : Direct.Instance} {f : Feed.Supply}
    {x : τ} {d : Directory} {sum : BitVec 128} {h : Nat} {t : View}
    {k v : Bytes}

theorem header (x : τ) (d : Directory) (h : Nat) (t : View) (sum : BitVec 128) :
    (Snapshot.mk x d h (some t) sum).header = Plan.cell t sum := by
  unfold Snapshot.header
  dsimp only
  rw [singleton]
  rfl

theorem absentKey (feed : Feed.Absent fixed c cmp del (Output fixed c cmp))
    (law : Machine.Miss fixed c cmp del (Output fixed c cmp))
    (contract : db.Contract c) (ok : Ready db c ⟨x, d, h, some t, sum⟩)
    (typed : Point.typed fixed k) (gone : lookup k t.rows = none) :
    Executes fixed c cmp pick ins del db ⟨x, d, h, some t, sum⟩ f k none := by
  obtain ⟨p, q, ret, _, noWrites, calls, launch⟩ :=
    law τ db x d contract ok.live h t f k sum (ok.start rfl).1 typed gone
  obtain ⟨path, trace, _, seen⟩ :=
    feed τ db x d contract ok.live h t f k sum (ok.start rfl).1 typed gone
  cases unique ret trace
  cases Plan.straight noWrites calls
  have complete := Publications.missed c k p
  refine withReturns (w := Plan.missed c k p) complete True.intro
    (by rw [WorkerPlan, header]; exact onCode launch)
    (Descent.missed ret seen)
    (fun _ eq _ hit => by cases eq; exact False.elim (hit gone)) ?_ ?_
  · intro post
    constructor
    · rintro (miss | hit)
      · exact (ret (fun search => post (Plan.missed c k search))).mp miss
      · exact False.elim (exclusive (succeeded ret) hit)
    · intro holds
      exact Or.inl ((ret (fun search => post (Plan.missed c k search))).mpr holds)
  intro σ i start installed boot boundary localABI out raw
  rw [AtEntry, header] at localABI
  obtain ⟨written, ⟨_, saved, head, post⟩, observe⟩ :=
    ServiceCall.finished (i := i) launch installed boot boundary localABI raw
  have debt := observe.2.2.1 saved
  rw [← singleton t] at gone
  rw [← gone] at saved
  refine immediate (root := some (t.root, sum)) (n := t.rows.length)
    contract ok written observe saved head debt (unchanged ok) ?_
  dsimp only
  rw [gone]
  exact post

end Update.Table
