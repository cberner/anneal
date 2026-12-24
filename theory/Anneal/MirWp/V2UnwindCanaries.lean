-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.V2UnwindShield

public section

/-!
# Panics that run a cleanup block

`canary_v2_unwinds` has a function that runs a cleanup block when it panics. It
satisfies a contract that lets it unwind. `canary_v2_undefined_cleanup` has the
same function with undefined behavior in the cleanup block, and the function is
not `WellFormedV2` for the argument that makes it panic. So no proof can verify
a function if one of its panics runs into undefined behavior.
-/

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics

/-- `fn f(ok: bool) { assert!(ok) }`, with a cleanup block that ends in
`last`. -/
noncomputable def bodyV2Cleanup (last : TerminatorKind) : Body := {
  argumentCount := 1
  locals := [.unit, .bool]
  basicBlocks := [
    { statements := []
      terminator :=
        .assert (.copy ⟨1, []⟩) true .boundsCheck 1 (.cleanup 2) },
    { statements := [], terminator := .return_ },
    { statements := [], terminator := last, cleanup := true }]
  identity := "canary_v2_cleanup"
}

noncomputable def progV2Cleanup (last : TerminatorKind) : Program := {
  bodies := [bodyV2Cleanup last]
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .unit
  panicStrategy := .unwind
  hasLocalPanicHandler := false
}

noncomputable def queryV2Cleanup (ok : Bool) : Query :=
  { args := [.bool ok], callerMem := ⟨[]⟩ }

/-- The function returns if `ok` holds, and otherwise it unwinds. -/
noncomputable def postV2Cleanup (ok : Bool) : TerminalOut → Prop
  | .returned _ => ok = true
  | .unwound _ => ok = false
  | .aborted _ => False

/-- The state at the start of `block`. -/
noncomputable def stateV2Cleanup (ok : Bool) (block : BasicBlockId) : State :=
  stateV2 (frameV2 0 block 0 [.immediate (some .unit),
    .immediate (some (.bool ok))]) ⟨[]⟩ (entryMemoryWithCaller ⟨[]⟩)

private theorem stepV2_panics (last : TerminatorKind) :
    evalStepV2 (progV2Cleanup last) (stateV2Cleanup false 0) =
      .step (stateV2Cleanup false 2) :=
  (evalStepV2_assert_panic rfl rfl rfl rfl rfl rfl rfl).trans
    (evalUnwindPanicV2_cleanup rfl rfl rfl rfl)

theorem canary_v2_unwinds (ok : Bool) :
    SatisfiesPostV2 (progV2Cleanup .unwindResume) (queryV2Cleanup ok)
      (postV2Cleanup ok) := by
  have hRuns : RunsV2 (progV2Cleanup .unwindResume) (postV2Cleanup ok)
      (stateV2Cleanup ok 0) := by
    cases ok with
    | true =>
      exact runsV2_step (s' := stateV2Cleanup true 1)
        (evalStepV2_assert_ok rfl rfl rfl rfl rfl rfl)
        (runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl) rfl)
    | false =>
      exact runsV2_step (stepV2_panics _)
        (runsV2_done (evalStepV2_unwindResume_root rfl rfl rfl rfl rfl rfl rfl
          rfl (deallocateFrameLocalsV2_of_noMemory rfl)) rfl)
  have hInit : initStateV2 (progV2Cleanup .unwindResume) (queryV2Cleanup ok) =
      .ok (stateV2Cleanup ok 0) := by
    cases ok <;> rfl
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  exact (wellFormed_and_spec_of_execV2_base _ _ _ _ hExec).1

/-- The panic for `false` runs into undefined behavior, so no proof can verify
the function. -/
theorem canary_v2_undefined_cleanup :
    ¬ WellFormedV2 (progV2Cleanup .unreachable) (queryV2Cleanup false) := by
  intro hWf
  have hPanics := stepV2_panics .unreachable
  have hFaults : evalStepV2 (progV2Cleanup .unreachable)
      (stateV2Cleanup false 2) = .fault .undefined := rfl
  have hStep : StepV2 (progV2Cleanup .unreachable) (stateV2Cleanup false 0)
      (.step (stateV2Cleanup false 2)) := by
    rw [← hPanics]
    exact stepV2_of_evalStepV2_ne_unsupported (by
      rw [hPanics]; intro h; cases h)
  have hFault : StepV2 (progV2Cleanup .unreachable) (stateV2Cleanup false 2)
      (.fault .undefined) := by
    rw [← hFaults]
    exact stepV2_of_evalStepV2_ne_unsupported (by
      rw [hFaults]; intro h; cases h)
  refine hWf.2 .undefined ?_
  unfold ReachesResultV2
  rw [show initStateV2 (progV2Cleanup .unreachable) (queryV2Cleanup false) =
    .ok (stateV2Cleanup false 0) from rfl]
  exact ⟨_, .tail (.refl _) hStep, hFault⟩

end Anneal.MirWp

end
