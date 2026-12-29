-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReplaceFeed
import ReplaceClient
import ReplaceCheck

namespace Replace
open Trusted.MirSemantics Trusted.Framework Update Update.Machine Spec TreeFlow
open WriterPage (page)
open Direct.Example (backend)
open Hit (c key)

-- Match the return from the segmented check against the independent
-- raw invocation. Neither the feed nor the write comparison receives
-- this return or a lookup on the input tree.
def FromService :=
  (∀ k v, Caller.invoke engine resume input k = some v → v = published) ∧
    Direct.Run backend c Hit.held plan.q.requests after ∧
    trial.Seen (some (little 8 9)) (some (page, 999)) 3 none published ∧
    Output true c compareWords Hit.db 0 (some Hit.tree)
      key (some value) (some (little 8 9)) store (some (page, 999)) 3

private theorem fromService (ok : check = true) : FromService := by
  have accept : trial.adding true c Direct.Calls.insertWord Hit.before key value
      plan = true := by
    rw [Plan.Trial.adding, Plan.Trial.check, Bool.and_eq_true]
    exact ⟨issued, ok⟩
  obtain ⟨w, g, ret, slot, proof⟩ :=
    (EmptyEdit.plans.1 Hit.base).2.2.2.1 _ _ trial Hit.dir 0 Hit.tree Hit.supply
      5 key value valid (Direct.Example.Pages.validBackend true)
      (fun _ => rfl) Hit.starts (submit _ accept)
  have eq : (w, g) = (path, Hit.root) :=
    (ret (fun z => z = (path, Hit.root))).mp (submit _ rfl)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  obtain ⟨out, _, _, unique, _, _, run, seen, post⟩ := proof
  have same : published = out := unique 6040 _ exercise.1
  subst out
  rw [← slot] at seen post
  exact ⟨unique, run, seen, post⟩

theorem exercisePlan : FromService := fromService checkedPlan

end Replace
