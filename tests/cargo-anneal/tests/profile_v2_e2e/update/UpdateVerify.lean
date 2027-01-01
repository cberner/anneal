-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateRun
import UpdateLaws
import UpdateFork
import UpdateSplit
import EntryCheckVerify
import MachineCode
import MachineMap
import ForwardMap
import PlanProof
import TableProof

namespace Update
open Trusted.MirSemantics

theorem extend (direct : Direct.Production) : Production := by
  have pages := direct.1.1.1.2.2.2.2.1
  have pack := TreeFlow.Rebuild.packed pages PageLog.leafPlan BuilderSplit.leaf
  exact production direct (TreeFlow.LeafCall.law pages)
    (TreeFlow.Rebuild.law pages pack)

theorem checked : Production := extend Direct.checked

-- From the same published page, take either an in-place replacement
-- or the deletion of the last row.
theorem sample : ∃ s, Direct.Example.Created s ∧
    Direct.Example.Replaced s ∧ Direct.Example.Last s := by
  obtain ⟨_, _, _, s, created, _⟩ :=
    Direct.Example.createOne Direct.checked checked
  exact ⟨s, created, Direct.Example.replaceOne checked created,
    Direct.Example.removeOne checked created⟩

theorem observed (runs : Native) : Machine.Checked :=
  ⟨fun c => Machine.maps Machine.fixed
    ((runs.1 c (Output true (Direct.words c) Spec.compareWords)
      (fun _ _ _ _ _ _ _ _ _ h => h)).1.1.2),
   fun c => Machine.maps Machine.variableWidth
    ((runs.2 c (Output false (Direct.slices c) Spec.compareBytes)
      (fun _ _ _ _ _ _ _ _ _ h => h)).1.1.2)⟩

theorem driven (runs : Native) : Machine.Driven :=
  ⟨fun c => Machine.forward Machine.fixed
    (runs.1 c (Output true (Direct.words c) Spec.compareWords)
      (fun _ _ _ _ _ _ _ _ _ h => h)),
   fun c => Machine.forward Machine.variableWidth
    (runs.2 c (Output false (Direct.slices c) Spec.compareBytes)
      (fun _ _ _ _ _ _ _ _ _ h => h))⟩

theorem plans (h : Machine.Driven) : Plan.Law :=
  ⟨fun c => Plan.checks (WordOrder.total { c with valueWidth := some 8 }) (h.1 c),
   fun c =>
    Plan.checks (ByteKeys.total { c with keyWidth := none, valueWidth := none })
      (h.2 c)⟩

def Table.Issued :=
  (∀ c, Table.Plans true (Direct.words c) Spec.compareWords (fun a _ => a)
    Direct.Calls.insertWord Direct.Calls.deleteWord) ∧
  ∀ c, Table.Plans false (Direct.slices c) Spec.compareBytes (Spec.byteSeparator none)
    Direct.Calls.insertBytes Direct.Calls.deleteBytes

theorem issued (proof : Production) (runs : Native) (h : Machine.Driven) :
    Table.Issued :=
  let bodies := proof.1.2.2.2.2
  ⟨fun c => Table.plans (Reach.againFirst (bodies c).1.2.2.1)
    ((runs.1 c _ (fun _ _ _ _ _ _ _ _ _ x => x)).1.2.2.2) (h.1 c),
   fun c => Table.plans (Reach.againFirst (bodies c).2.2.2.1)
    ((runs.2 c _ (fun _ _ _ _ _ _ _ _ _ x => x)).1.2.2.2) (h.2 c)⟩

theorem tables (proof : Production) (runs : Native) (h : Machine.Driven) :
    Table.Law :=
  let ready := issued proof runs h
  ⟨fun c => (ready.1 c).edits, fun c => (ready.2 c).edits⟩

theorem verify : UnitTheoremV2 ⟨Captured.program, specs⟩ := by
  let ⟨scope, width, profile, present, entry, unique, safe, direct⟩ := Direct.verify
  have controller := direct.2.2.2.1
  have proof := extend controller
  have runs := native controller.1.1.1.2.2.2.2.1 proof direct.2.2.2.2
  exact ⟨scope, width, profile, present, entry, unique, safe, direct, rfl, proof,
    runs, ⟨observed runs, EditCheck.Worker.verified, plans (driven runs),
      tables proof runs (driven runs)⟩, driven runs⟩

open Direct.Example

-- Apply the production service contract to encoded pages in both
-- representations. Check the exact rows after a split into four
-- entries and a merge back to three on independently built inputs.
theorem repairs :
    (∀ w, Pages.Forked w ∧ Pages.Merged w) ∧
      ∃ s, Created s ∧ Rebuilt s ∧ Split s := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, available, _⟩ := verify
  obtain ⟨s, created, _⟩ := sample
  exact ⟨fun w => ⟨Pages.forkOne available w, Pages.mergeOne available w⟩,
    s, created, rebuildReturnsOld available created, splitOne available created⟩

end Update
