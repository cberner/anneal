-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableResult
import PublicationsPlans
import PublicationsPrefix
import PlanEmpty
import TableRecursive
import DescentEvents

namespace Update.Table
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {db : Direct.Backend τ} {ins del : Direct.Instance} {f : Feed.Supply}
    {x : τ} {d : Directory} {sum : BitVec 128} {h : Nat} {t : View}
    {k v : Bytes}

theorem empty (law : RemoveEmpty fixed c del (Output fixed c cmp))
    (contract : db.Contract c) (ok : Ready db c ⟨x, d, 0, none, sum⟩)
    (typed : Point.typed fixed k) :
    Executes fixed c cmp pick ins del db ⟨x, d, 0, none, sum⟩ f k none := by
  obtain ⟨q, noWrites, calls, launch⟩ := law τ db x k typed
  cases Plan.straight noWrites calls
  have complete := Publications.idle
  refine withReturns (w := Plan.idle) complete True.intro (onCode launch)
    ⟨.idle, True.intro, Descent.idle⟩
    (fun _ bad => by cases bad) (fun _ => Iff.rfl) ?_
  intro σ i start installed boot boundary localABI out raw
  obtain ⟨written, ⟨_, saved, head, post⟩, observe⟩ :=
    ServiceCall.finished (i := i) launch installed boot boundary localABI raw
  exact immediate (root := none) (n := 0) contract ok written observe saved head
    (observe.2.2.1 saved) (unchanged ok) post

theorem create (law : Machine.Create fixed c ins (Output fixed c cmp))
    (first : Reach.AfterFirst c)
    (contract : db.Contract c) (ok : Ready db c ⟨x, d, 0, none, sum⟩)
    (space : Space fixed c cmp pick db ⟨x, d, 0, none, sum⟩ f k (some v)) :
    Executes fixed c cmp pick ins del db ⟨x, d, 0, none, sum⟩ f k (some v) := by
  let g := f.reserve 0 (leafSize c [(k, v)])
  obtain ⟨size, store⟩ := space
  obtain ⟨q, sub, top, ⟨es, ds, log, effect⟩, launch⟩ :=
    law τ db x d contract ok.live g.p g.buf k v ok.pages size store
  have same : q = (Plan.spawn c g.p g.buf k v).q :=
    Schedule.eq_of_fields es ds log effect sub top
  subst q
  have complete := Publications.spawn c g.p g.buf k v
  refine withReturns (w := Plan.spawn c g.p g.buf k v) complete
    (Header.spawn fixed _ _ _ _ _) (onCode launch)
    ⟨.idle, True.intro, Descent.spawn _ _ _⟩
    (fun _ bad => by cases bad) (fun _ => Iff.rfl) ?_
  intro σ i start installed boot boundary localABI out raw
  obtain ⟨written, ⟨saved, head, post⟩, observe⟩ :=
    ServiceCall.finished (i := i) launch installed boot boundary localABI raw
  exact immediate (root := some (g.p, stale)) (n := 1) contract ok written observe
    saved head (observe.2.2.1 saved) (first _ _ _ _ _ _ ok.pages size store) post

end Update.Table
