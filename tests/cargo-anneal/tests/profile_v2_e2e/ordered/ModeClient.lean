-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ModeProof
import MachineRunSpec

namespace Ordered.CheckModes
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

-- Ask both directions of the law. Requiring the opposite mode must
-- fail, even if the proposed claim happens to be true in both modes.
def Uses (p : Program) (f : Nat → RunWatch → Prop) :=
  ∀ id, ofRunsTb { p with entryDefId := id } (f id) ∧
    (∀ q step, wellFormedRunsTb { p with entryDefId := id } q (f id) step) ∧
    ¬ ofRunsTb { p with entryDefId := id } (· = watchedRuns)

private theorem useMode {p : Program} (law : Agrees p)
    {f : Nat → RunWatch → Prop}
    (proof : ∀ n, f n unwatchedRuns) : Uses p f := by
  intro entry
  have both := law entry (f entry)
  refine ⟨both.1.mpr (proof entry), fun q step =>
    (both.2 q step).mpr (proof entry), ?_⟩
  intro wrong
  have bad : unwatchedRuns = watchedRuns := (law entry _).1.mp wrong
  cases bad

def chosen (_ : Nat) (r : RunWatch) := r = unwatchedRuns

-- The public writer uses the same machine to start the call and
-- step it through the selected wrapper.
def Writer (id : Nat) (r : RunWatch) :=
  let p := { WriteMir.program with entryDefId := id }
  (Update.Machine.borrows id).boot =
    initStateTbWith (runs := r) p WriteMir.tbProgramMeta ∧
  (Update.Machine.borrows id).tick =
    evalStepTbWith (runs := r) p WriteMir.tbProgramMeta 0

def Pages :=
  Uses ByteMir.program chosen ∧ Uses BranchMir.program chosen ∧
  Uses BuildMir.program chosen ∧ Uses EditMir.program chosen ∧
  Uses EraseMir.program chosen ∧ Uses FillMir.program chosen ∧
  Uses FlowMir.program chosen ∧ Uses GateMir.program chosen ∧
  Uses LeafMir.program chosen ∧ Uses PlanMir.program chosen ∧
  Uses RawMir.program chosen ∧ Uses ReadMir.program chosen ∧
  Uses SplitMir.program chosen

private theorem pagePrograms (m : PageModes) : Pages := by
  obtain ⟨sep, branch, build, edit, erase, fill, flow, gate, leaf,
    plan, raw, read, split⟩ := m
  have one {p : Program} (a : Agrees p) : Uses p chosen :=
    useMode a (fun _ => rfl)
  exact ⟨one sep, one branch, one build, one edit, one erase, one fill,
    one flow, one gate, one leaf, one plan, one raw, one read, one split⟩

def Selection :=
  Uses GetMir.program chosen ∧ Uses WriteMir.program Writer ∧
  Uses RangeMir.program chosen ∧ Uses MoveMir.program chosen ∧
  Uses PublicMir.program chosen ∧ Uses InsertRunMir.program chosen ∧ Pages

theorem selected (m : RunModes) : Selection :=
  ⟨useMode m.1 (fun _ => rfl), useMode m.2.1 (fun _ => ⟨rfl, rfl⟩),
    useMode m.2.2.1 (fun _ => rfl), useMode m.2.2.2.1 (fun _ => rfl),
    useMode m.2.2.2.2.1 (fun _ => rfl), useMode m.2.2.2.2.2.1 (fun _ => rfl),
    pagePrograms m.2.2.2.2.2.2⟩

end Ordered.CheckModes
