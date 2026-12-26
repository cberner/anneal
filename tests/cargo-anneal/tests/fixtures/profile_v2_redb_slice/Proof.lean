-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import Expected
import Anneal.MirWp.V2StepShield
import Anneal.MirSymExec.V2.Program.Contract

namespace Proof

open Anneal.MirSymExec.V2.ProgramExec
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Captured

-- The single assignment retags a copy of the caller's reference.
-- Its entry validity also discharges the checks on returning the slice.
private theorem establishes : Establishes program 0 body_0 Spec.fromBytes := by
  refine ⟨rfl, (by unfold BodyStaticAdmittedV2; decide), ?_⟩
  intro q hv
  have hi := PlainEntry.init (p := program) (id := 0) (fun _ => rfl) hv
  let ⟨id, off, n, args, hc, hr⟩ := validEntryArgsV2_slice_u8_inv (reqMut := .shared) rfl hv
  rw [args] at hi
  let v := Val.slicePtr ⟨id, off, .isize⟩ n
  have valid := refsValidInMem_of_refValid hr
  have run : RunsV2 (entryProgForBody program 0) (fun o => o = .returned ⟨v, q.callerMem⟩)
      (enter root 0 body_0 q.callerMem (entryMemoryWithCaller q.callerMem) [v]) := by
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_useRetag_copy_ok rfl rfl rfl valid) rfl) ?_
    exact runsV2_done (evalStepV2_return_entry_ok hc rfl rfl rfl rfl rfl rfl rfl
      rfl (refsStayInCallerMem_of_refValid hr) valid spansDisjoint_single) rfl
  let ⟨_, result⟩ := execProgV2_of_runsV2 hi run
  let ⟨hw, hb, hn, hp⟩ := spec_and_behaviorV2_of_exec_eq result
  refine ⟨hw, _, ?_, hb, hn, hp _ rfl⟩
  unfold Spec.fromBytes
  rw [args]

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i with
    | zero => injection h with he; subst he; exact establishes.safe
    | succ i => cases h
  · exact ⟨body_0, rfl, rfl, fun q hv => (establishes.2.2 q hv).2⟩

end Proof
