-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PlanEmpty
import EntryPrimitiveInsert

namespace Update.Plan
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {b : Direct.Instance}

theorem added (law : Machine.Insert fixed c cmp pick b (Output fixed c cmp)) :
    Insert fixed c cmp pick b := by
  intro σ τ a d h t f sum k v valid contract track start op ok
  obtain ⟨_, ret, _, _⟩ := Direct.Primitive.insertEnsures (f.input c cmp) pick
    d a.initial c h t.root sum k v _ ok
  have success : Direct.Primitive.Success op := (ret _).mpr trivial
  obtain ⟨w, g, q, result, _, _, old, sub, top, calls, launch⟩ :=
    law τ a.db a.before d contract track h t f sum k v start success
  -- Reconcile the expected guard with the actual source slot before
  -- comparing the calls. The check has no access to the abstract map.
  rw [← old] at calls
  obtain ⟨es, ds, log, effect⟩ := calls
  have same : q = (insert t.rows.length w g).q :=
    Schedule.eq_of_fields es ds log effect sub top
  subst q
  have checked := (result (fun z =>
    a.adding fixed c b (cell t sum) k v (insert t.rows.length z.1 z.2) = true)).mp ok
  have ran := Trial.executed (a := a) (w := insert t.rows.length w g)
    valid rfl launch checked
  refine ⟨w, g, result, old, ran.map ?_⟩
  intro out observed
  obtain ⟨⟨saved, head, passive, map⟩, read⟩ := observed
  exact ⟨Trial.seen read saved head rfl (Trial.noDebt read saved passive), map⟩

end Update.Plan
