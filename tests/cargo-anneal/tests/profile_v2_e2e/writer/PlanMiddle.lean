-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HitClient
import MissCheck

namespace Hit
open Spec Update Update.Machine Trusted.Framework Trusted.MirSemantics
open WriterPage (page)
open Direct.Example (Cache backend)

noncomputable def trial : Plan.Trial State Cache :=
  ⟨test, backend, history held, 3600⟩

-- The published history is empty while the guard holds the mutable
-- page. Compare the page after its real destructor with every release.
def FromService :=
  lookup key tree.rows = some (little 8 9) ∧
   ∃ out n, Caller.invoke engine resume input n = some out ∧
    trial.Seen (some (little 8 9)) (some (page, 999)) 2
      (some ⟨page, 1, some 8⟩) out ∧
    (∃ y, Direct.Release backend c held job y) ∧
    ∀ y, Direct.Release backend c held job y →
      Direct.Run backend c held job.pending y ∧
      Guard.Pending c job db (backend.read y) ∧
      Released out (backend.read y page) ∧
      Output true c compareWords db 0 (some tree)
        key none (some (little 8 9)) (backend.read y) (some (page, 999)) 2

theorem fromService : FromService := by
  have valid : trial.Valid true c (removeId true) :=
    ⟨.ordinary, rfl, rfl, rfl, fun _ _ _ h => by cases h⟩
  have ok : trial.cutting true c body before key ⟨schedule, some (.keep page 2)⟩ =
      true := by
    rw [Plan.Trial.cutting, Plan.Trial.check, Bool.and_eq_true]
    exact ⟨rfl, checked⟩
  obtain ⟨j, w, g, plan, ret, chosen, ran⟩ :=
    (EmptyEdit.plans.1 base).2.2.2.2 _ _ trial dir 0 tree supply key 5 valid
      (Direct.Example.Pages.validBackend true) (fun _ => rfl) starts (fun _ => rfl)
      (submit _ (congrArg some ok))
  have eq : (j, w, g) = (job, .leaf, root) :=
    (ret (fun z => z = (job, .leaf, root))).mp (submit _ rfl)
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj eq
  obtain ⟨out, n, works, only, _, _, _, i, v, slot, item, prior, read, next, all⟩ := ran
  change [1] = [i] at slot
  cases (List.cons.inj slot).1
  change some (key, little 8 9) = some (key, v) at item
  cases Option.some.inj item
  obtain ⟨_, _, _, ⟨seen, machine⟩, result⟩ := exercise
  obtain ⟨actual, _, _, _, _, _, _, released⟩ := result seen machine
  have same : seen = out := only _ _ actual.2.2.1
  subst seen
  refine ⟨prior, out, n, works 0, read, next, ?_⟩
  intro y release
  obtain ⟨run, _, pending, post⟩ := all y release
  exact ⟨run, pending rfl, (released y release).2.1, post⟩

end Hit

namespace Miss
open Spec Update Update.Machine Trusted.Framework Trusted.MirSemantics
open WriterPage (page)
open Direct.Example (Cache backend)
open Hit (engine c body held resolve resume tree dir rows supply)

noncomputable def trial : Plan.Trial State Cache :=
  ⟨test, backend, Hit.history held, 3600⟩

-- Compute absence from the search itself. A miss has neither a page
-- write nor an erase obligation, and the original checksum survives.
theorem fromService :
    lookup key tree.rows = none ∧
      ∃ out n, Caller.invoke engine resume input n = some out ∧
        trial.held = held ∧ trial.Seen none (some (page, 5)) 3 none out ∧
        Output true c compareWords Hit.db 0 (some tree) key none none
          Hit.db (some (page, 5)) 3 := by
  have valid : trial.Valid true c (removeId true) :=
    ⟨.ordinary, rfl, rfl, rfl, fun _ _ _ h => by cases h⟩
  have ok : trial.cutting true c body Hit.before key ⟨schedule, none⟩ = true := by
    rw [Plan.Trial.cutting, Plan.Trial.check, Bool.and_eq_true]
    exact ⟨rfl, checked⟩
  obtain ⟨p, ret, gone, out, n, works, _, _, _, _, noWrites, read, post⟩ :=
    (EmptyEdit.plans.1 Hit.base).2.2.1 _ _ trial dir 0 tree supply key 5 valid
      (Direct.Example.Pages.validBackend true) (fun _ => rfl) Hit.starts
      (fun _ => rfl) ⟨⟨rfl, Nat.le_refl 3⟩, ok⟩
  have pos : p = .stop page Hit.image rows 3 page false :=
    (ret (fun s => s = .stop page Hit.image rows 3 page false)).mp
      ⟨⟨rfl, Nat.le_refl 3⟩, rfl⟩
  cases pos
  exact ⟨gone, out, n, works 0, noWrites, read, post⟩

end Miss
