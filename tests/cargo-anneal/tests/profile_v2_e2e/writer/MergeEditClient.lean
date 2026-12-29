-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MergeEditLayout
import RedbKernel

namespace MergeEdit
open Trusted.MirSemantics Trusted.Framework Update Update.Machine Spec TreeFlow
open Direct.Example (backend Cache)
open SplitEdit (target after key value old)
open Hit (c)

noncomputable def trial : Plan.Trial State Cache :=
  ⟨test, backend, history, budget⟩

def root : Child := (target 5, 999)

-- The promoted child carries the original three rows. The copy of
-- the old value must survive both the page retirement and the merge.
def Merged :=
  trial.Ran c plan fun out =>
    trial.Seen (some value) (some root) 3 none out ∧
    (∃ y, Direct.Release backend c final job y) ∧
    (∀ y, Direct.Release backend c final job y → y = final) ∧
    Output true c compareWords after.read 1 (some tree) key none (some value)
      final.read (some root) 3 ∧
    ∃ level, ∀ k, readKey c final.read compareWords (level + 1)
        (some (target 5)) k = some (lookup k old)

theorem fromService (ok : check = true) : Merged := by
  have accept : trial.cutting true c Direct.Calls.deleteWord before key plan = true := by
    rw [Plan.Trial.cutting, Plan.Trial.check, Bool.and_eq_true]
    exact ⟨issued, ok⟩
  have good : trial.Valid true c 11 := by
    refine ⟨?_, rfl, rfl, rfl, valid⟩
    change Plan.Installed 11 (SlotScan.run 11)
    rw [SlotScan.engine]
    exact .ordinary
  have checked : (Plan.delete true c key 4 job path last).map
      (trial.cutting true c Direct.Calls.deleteWord before key) = some true := by
    rw [selected, Option.map_some, accept]
  obtain ⟨j, w, g, selectedPlan, ret, chosen, proof⟩ :=
    (EmptyEdit.plans.1 Hit.base).2.2.2.2 _ _ trial dir 1 tree supply key 999
      good (Direct.Example.Pages.validBackend true) tracks starts (fun _ => rfl)
      (submit _ checked)
  have eq : (j, w, g) = (job, path, last) :=
    (ret (fun z => z = (job, path, last))).mp (submit _ rfl)
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj eq
  cases Option.some.inj (selected.symm.trans chosen)
  obtain ⟨out, n, works, unique, count, len, run, i, v, slot, item, prior, seen,
    next, all⟩ := proof
  change [0] = [i] at slot
  cases (List.cons.inj slot).1
  change some (key, value) = some (key, v) at item
  cases Option.some.inj item
  refine ⟨out, n, works, unique, count, len, run, seen, next,
    fun y h => (all y h).2.1 rfl, ?_⟩
  obtain ⟨y, h⟩ := next
  obtain ⟨_, release, _, post⟩ := all y h
  rw [release rfl, prior] at post
  refine ⟨post, ?_⟩
  obtain ⟨level, view, atRoot, _, _, _, delta⟩ := post
  refine ⟨level, fun k => ?_⟩
  have read := delta.read k
  change view.map View.root = some (target 5) at atRoot
  rw [atRoot] at read
  have exactMap : Update.rows view = old := by
    rw [delta.exactRows]
    redb_kernel_refl
  rw [← exactMap]
  by_cases found : k = key
  · subst k
    rw [delta.current]
    rw [ite_eq_left rfl] at read
    exact read
  · rw [delta.others _ found]
    rw [ite_eq_right found] at read
    exact read

theorem versions :
    final.read (target 2) = none ∧ final.read (target 3) = none ∧
    final.read (target 4) = none ∧ final.read (target 5) = some SplitEdit.image :=
  ⟨rfl, rfl, rfl, rfl⟩

end MergeEdit
