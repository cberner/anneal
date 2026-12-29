-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplitEditLayout
import EmptyCase
import RedbKernel

namespace SplitEdit
open Trusted.MirSemantics Trusted.Framework Update Update.Machine Spec TreeFlow
open WriterPage (page)
open Direct.Example (backend Cache)
open Hit (c row)

noncomputable def trial : Plan.Trial State Cache :=
  ⟨test, backend, history, budget⟩

def root : Child := (target 4, 999)

-- The full ordered map and the observations of this one public
-- return must describe the same root in the resulting storage.
def Split :=
  trial.Ran c plan fun out =>
    trial.Seen none (some root) 4 none out ∧
    Output true c compareWords store 0 (some tree) key (some value) none
      after.read (some root) 4 ∧
    ∃ level, ∀ k, readKey c after.read compareWords (level + 1)
        (some (target 4)) k = some (lookup k pairs)

theorem fromService (ok : check = true) : Split := by
  have accept : trial.adding true c Direct.Calls.insertWord Hit.before key value
      plan = true := by
    rw [Plan.Trial.adding, Plan.Trial.check, Bool.and_eq_true]
    exact ⟨issued, ok⟩
  have good : trial.Valid true c 7 := by
    refine ⟨?_, rfl, rfl, rfl, valid⟩
    change Plan.Installed 7 (SlotScan.run 7)
    rw [SlotScan.engine]
    exact .ordinary
  obtain ⟨w, g, ret, slot, proof⟩ :=
    (EmptyEdit.plans.1 Hit.base).2.2.2.1 _ _ trial dir 0 tree feed
      5 key value good (Direct.Example.Pages.validBackend true)
      (fun _ => rfl) starts (submit _ accept)
  have eq : (w, g) = (path, grant 2) :=
    (ret (fun z => z = (path, grant 2))).mp (submit _ rfl)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  obtain ⟨out, n, works, unique, count, len, run, seen, post⟩ := proof
  rw [← slot] at seen post
  refine ⟨out, n, works, unique, count, len, run, seen, post, ?_⟩
  obtain ⟨level, view, atRoot, _, _, _, delta⟩ := post
  refine ⟨level, fun k => ?_⟩
  have h := delta.read k
  change view.map View.root = some (target 4) at atRoot
  rw [atRoot] at h
  have exactMap : Update.rows view = pairs := by
    rw [delta.exactRows]
    redb_kernel_refl
  rw [← exactMap]
  by_cases found : k = key
  · subst k
    rw [delta.current]
    rw [ite_eq_left rfl] at h
    exact h
  · rw [delta.others _ found]
    rw [ite_eq_right found] at h
    exact h

theorem versions :
    after.read page = none ∧ after.read (target 2) = some (leafBytes 0 8) ∧
    after.read (target 3) = some (leafBytes 2 10) ∧
    after.read (target 4) = some branchBytes := ⟨rfl, rfl, rfl, rfl⟩

end SplitEdit
