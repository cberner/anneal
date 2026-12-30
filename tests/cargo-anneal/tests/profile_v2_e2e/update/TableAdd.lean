-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableAbsent
import DescentInsert

namespace Update.Table
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {db : Direct.Backend τ} {ins del : Direct.Instance} {f : Feed.Supply}
    {x : τ} {d : Directory} {sum : BitVec 128} {h : Nat} {t : View}
    {k v : Bytes}

-- The readiness and return theorems must use the same primitive
-- operation. Its continuation determines both the path and the grant.
theorem add (feed : Feed.Adds fixed c cmp pick ins (Output fixed c cmp))
    (law : Machine.Insert fixed c cmp pick ins (Output fixed c cmp))
    (contract : db.Contract c) (ok : Ready db c ⟨x, d, h, some t, sum⟩)
    (space : Space fixed c cmp pick db ⟨x, d, h, some t, sum⟩ f k (some v)) :
    Executes fixed c cmp pick ins del db ⟨x, d, h, some t, sum⟩ f k (some v) := by
  obtain ⟨base, limits⟩ := ok.start rfl
  obtain ⟨size, room⟩ := space
  obtain ⟨path, grant, route, _, _, _, _, _, ready, obs⟩ :=
    feed τ db x d contract ok.live h t f sum k v base limits size room
  obtain ⟨w, g, q, ret, _, _, old, sub, top, calls, launch⟩ :=
    law τ db x d contract ok.live h t f sum k v base (succeeded route)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (unique ret route)
  rw [← old] at calls
  obtain ⟨es, ds, log, effect⟩ := calls
  have same : q = (Plan.insert t.rows.length w g).q :=
    Schedule.eq_of_fields es ds log effect sub top
  subst q
  have complete := Publications.insert t.rows.length w g
  refine withReturns (w := Plan.insert t.rows.length w g) complete
    (Header.insert fixed _ _ _)
    (by rw [WorkerPlan, header]; exact onCode launch)
    (Descent.insert ret obs) (fun _ _ bad => by cases bad) ?_ ?_
  · intro post
    exact ret (fun z => post (Plan.insert t.rows.length z.1 z.2))
  intro σ i start installed boot boundary localABI out raw
  rw [AtEntry, header] at localABI
  obtain ⟨written, ⟨saved, head, passive, post⟩, observe⟩ :=
    ServiceCall.finished (i := i) launch installed boot boundary localABI raw
  have debt := Plan.noRemoval observe.2.2 saved passive
  have prior : lookup k (rows (some t)) = lookup k t.rows := by rw [singleton]
  rw [← prior] at saved post
  exact immediate (root := some (w.up.install g).1) (n := w.up.r.length t.rows.length)
    contract ok written observe saved head debt ready post

end Update.Table
