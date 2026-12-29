-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CheckedReturn
import TableInput
import TableBytes

namespace CheckedCalls
open Trusted.MirSemantics Trusted.Framework Spec Dispatch TreeFlow Update Update.Machine
open Direct.Example (Cache backend initialCache)
open TableBytes (fresh empty grant)
open WriterPage (page)

open TableExample (start ready room)
open Hit (c key supply schedule held)

-- The page history stops before the one outstanding erase. The
-- resulting table must be ready after every permitted release.
example : Covers true c compareWords start key none schedule Hit.test
    (Hit.history held) supply 3600 := by
  obtain ⟨q, issued, _, ⟨_, finite⟩, _⟩ :=
    EmptyEdit.tables.1 Hit.base _ backend (Direct.Example.Pages.validBackend true)
      start supply key none ready room
  have eq : q = schedule := (issued (· = schedule)).mp
    (Or.inr (Hit.submit _ ⟨⟨schedule, some (.keep page 2)⟩, rfl, rfl⟩))
  subst q
  refine finite State Hit.test (Hit.history held) 3600
    ⟨.ordinary, rfl, rfl, rfl, fun _ _ _ h => by cases h⟩ rfl ?_
  refine Or.inr (Hit.submit _ ⟨⟨schedule, some (.keep page 2)⟩, rfl, ?_⟩)
  constructor
  · change Hit.trial.cutting true c Hit.body Hit.before key _ = true
    rw [Plan.Trial.cutting, Plan.Trial.check, Bool.and_eq_true]
    exact ⟨rfl, Hit.checked⟩
  · have valid : Hit.task.Prepared Hit.method backend (Hit.history held) :=
      ⟨rfl, rfl, rfl, rfl, (fun _ _ _ e => by cases e), rfl⟩
    obtain ⟨_, _, _, boot, run, _, reply⟩ :=
      EditCheck.Worker.accepted valid (init := Hit.init) Hit.checked
    obtain ⟨_, eq⟩ := EmptyEdit.recordedOut Hit.sequence boot run
    change (Hit.task.report Hit.method Hit.init).any
      (Memory.agrees Hit.resolve Hit.db) = true
    rw [reply, eq]
    redb_kernel_refl


section
open EmptyEdit (bytes base word slice wordTb sliceTb)
open Direct.Example.Pages (cmp)

private def Vacant {σ : Type} (t : EditCheck.Case σ) :=
  Covers t.fixed t.c (cmp t.fixed) empty bytes none Plan.idle.q t
    (Hit.history initialCache) grant 200

private theorem vacant {σ : Type} (t : EditCheck.Case σ) {post : Post}
    (program : Plan.Installed (removeId t.fixed) t.e)
    (entry : t.id = removeId t.fixed)
    (shape : t.c = if t.fixed then Direct.words base else Direct.slices base)
    (check : EmptyEdit.check t (remove t.fixed) = true)
    (run : EmptyEdit.ExampleRun t (remove t.fixed) post) : Vacant t := by
  have law : Table.Edits t.fixed t.c (cmp t.fixed) (choose t.fixed)
      (insert t.fixed) (remove t.fixed) := by
    rw [shape]
    cases t.fixed
    · exact EmptyEdit.tables.2 base
    · exact EmptyEdit.tables.1 base
  have contract : backend.Contract t.c := by
    intro x _ p out _ _
    exact ⟨⟨⟨_, _, false⟩, rfl, rfl⟩, fun _ change => change⟩
  have pages : TreeFlow.RemovePath.Inputs t.c Direct.Example.dir
      (backend.read initialCache) := by
    rw [shape]
    cases t.fixed <;> exact
      ⟨⟨by decide, fun _ h => (by cases h <;> decide), fun _ h => by cases h <;> decide⟩,
        fun _ _ _ _ h => (by cases h), fun _ _ h => by cases h⟩
  unfold Vacant
  refine covered Plan.idle law contract (fresh pages) ?_ (fun _ h => h)
    ⟨program, entry, rfl, rfl, fun _ _ _ h => by cases h⟩ rfl ?_ ?_
  · intro fixed
    rfl
  · unfold passes
    rw [Plan.Trial.cutting, Plan.Trial.check, Bool.and_eq_true]
    exact ⟨rfl, check⟩
  · obtain ⟨_, _, _, _, _, _, ⟨out, actual⟩, all⟩ := run
    obtain ⟨invoked, _, _, _, quiet, _⟩ := all out actual
    exact ⟨3600, out, invoked.2.2.1, quiet⟩

-- Both profiles must issue the same empty deletion with no writes,
-- even though their installed readers use different operand rules.
example : Vacant word ∧ Vacant wordTb ∧ Vacant slice ∧ Vacant sliceTb :=
  ⟨vacant word .ordinary rfl rfl EmptyEdit.wordCheck EmptyEdit.exercise.1.1,
    vacant wordTb .tagged rfl rfl EmptyEdit.wordTbCheck EmptyEdit.exercise.1.2,
    vacant slice .ordinary rfl rfl EmptyEdit.sliceCheck EmptyEdit.exercise.2.1,
    vacant sliceTb .tagged rfl rfl EmptyEdit.sliceTbCheck EmptyEdit.exercise.2.2⟩

end
end CheckedCalls
