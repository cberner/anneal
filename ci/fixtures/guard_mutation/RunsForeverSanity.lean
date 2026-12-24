-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.Boundary
import RunEndTbSanity

/-!
# Positive Sanity Check for Runs That Never End in Guard-Mutation CI

`RunEndTbSanity` does not import `EndlessRunsKeptTb`. A run that keeps to the
places of its arguments has this property on the mutant of
`Trusted/MirSemantics/Boundary.lean` whose guard names this module.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- `fn(flag: &mut bool) { loop {} }`, as the first function of a program. -/
def endlessProgram : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    hasLocalPanicHandler := false
    bodies := [{
      argumentCount := 1
      identity := "guard::endless"
      locals := [.unit, endMut .bool]
      basicBlocks := [{ statements := [], terminator := .goto 0 }] }] }

/-- A state in which a run has used every byte of the allocation that `flag`
points to. -/
noncomputable def endlessState (memory : List Allocation) : StateTb :=
  endState [endMut .bool] [endPtr 1] memory memory

/-- The state in which the run starts. -/
noncomputable def endlessStart (memory : List Allocation) : StateTb :=
  match initStateTbWith (runs := watchedRuns) endlessProgram {}
      ⟨[endPtr 1], ⟨memory⟩⟩ with
  | .ok start => start
  | .error _ => endlessState memory

/-- If the allocation has only the byte `*flag`, the run may stay in that state
forever. -/
theorem positive_sanity_endless_run :
    let memory := [endMemory 1 [1]]
    EndlessRunsKeptTb (runs := watchedRuns)
      (fun _ next => next = .step (endlessState memory)) endlessProgram {}
      ⟨[endPtr 1], ⟨memory⟩⟩ := by
  intro memory trace hstart hsteps n
  cases n with
  | zero =>
    have h : trace 0 = endlessStart memory := by
      unfold endlessStart
      rw [hstart]
    rw [h]
    rfl
  | succ n =>
    rw [StepResult.step.inj (hsteps n)]
    rfl

end GuardMutation
