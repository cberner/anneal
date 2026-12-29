-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LastClient
import PlanDeleteSpec

namespace Last
open Spec Update Update.Machine Trusted.Framework Trusted.MirSemantics
open Hit (c engine)
open WriterPage (page)
open FirstInsert (key value)
open Direct.Example (Cache backend)
open TreeFlow Dispatch

-- Exercise the plan checker without giving it the schedule, the
-- expected guard or the callback result. A different key cannot
-- select the row, even on this one-row page.
noncomputable def trial : Plan.Trial State Cache :=
  ⟨test, backend, history, 3600⟩

example : Plan.delete true c [] 1 job .leaf Hit.root = none := by rfl

def FromService :=
  ∃ out n, (∀ k, Caller.invoke engine resume input (n + k) = some out) ∧
    (∀ k v, Caller.invoke engine resume input k = some v → v = out) ∧
    version out.callerMem = 1 ∧
    Direct.Run backend c prior [⟨page, .retire⟩] retired ∧
    Memory.value resolve retired.read out = some (some (value true)) ∧
    Memory.root engine.program 11 input out.callerMem = some none ∧
    Memory.owed resolve out = some none ∧
    (∃ y, Direct.Release backend c retired job y) ∧
    ∀ y, Direct.Release backend c retired job y →
      y = retired ∧ Output true c compareWords prior.read 0 (some tree)
        (key true) none (some (value true)) y.read none 0

theorem fromService (law : Plan.Delete true c compareWords Hit.pick Hit.body) :
    FromService := by
  have valid : trial.Valid true c (removeId true) :=
    ⟨.ordinary, rfl, rfl, rfl, prepared.physical⟩
  have accepts : trial.cutting true c Hit.body before (key true)
      ⟨schedule, some .empty⟩ = true :=
    by
      rw [Plan.Trial.cutting, Plan.Trial.check, Bool.and_eq_true]
      exact ⟨prepared.checked, checked⟩
  obtain ⟨j, w, g, plan, ret, chosen, ran⟩ :=
    law _ _ trial dir 0 tree Hit.supply (key true) 999 valid
      (Direct.Example.Pages.validBackend true) tracked starts (fun _ => rfl)
      (submit _ (congrArg some accepts))
  have eq : (j, w, g) = (job, .leaf, Hit.root) :=
    (ret (fun z => z = (job, .leaf, Hit.root))).mp (submit _ rfl)
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj eq
  change some (Plan.Work.mk schedule (some .empty)) = some plan at chosen
  cases Option.some.inj chosen
  obtain ⟨out, n, ran, unique, saved, _, run, i, v, slot, item, _,
    ⟨read, root, _, owed⟩, next, all⟩ := ran
  change [0] = [i] at slot
  cases (List.cons.inj slot).1
  change some (key true, value true) = some (key true, v) at item
  cases Option.some.inj item
  refine ⟨out, n, ran, unique, saved, run, read, root, owed, next, ?_⟩
  intro y release
  obtain ⟨_, now, _, map⟩ := all y release
  exact ⟨now rfl, map⟩

theorem exercisePlan : FromService :=
  fromService (EmptyEdit.plans.1 Hit.base).2.2.2.2

end Last
