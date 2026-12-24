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
import Trusted.MirSemantics.Step
import RunEndTbSanity

/-!
# Positive Sanity Check for the Steps That End a Run in Guard-Mutation CI

`RunEndTbSanity` does not import these steps. An ordinary run ends in each of
the three ways on every single-guard mutant of
`Trusted/MirSemantics/Step/CallsTermV2.lean` whose guard names this module.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- A run that leaves the `bool` `true` in `*flag` returns, unwinds, or aborts,
as it would if nothing watched it. -/
theorem positive_sanity_run_steps :
    let runs := watchedRuns
    let program := endProgram .unit
    let body := endBody .unit
    let frame : FrameTb :=
      { frameId := 1
        frame := {
          defId := 0, blockIdx := 0, stmtIdx := 0
          locals := [.immediate (some .unit), .immediate (some (endPtr 1))] }
        localTags := [.none, .none] }
    endOf (evalTerminatorTb (runs := runs) program {} body
        { statements := [], terminator := .return_ } frame [] (flagState 1)
        .unwind false false) = .returned ∧
      endOf (propagateUnwindTb (runs := runs) program (flagState 1) []) =
        .unwound ∧
      endOf (evalUnwindPanicTb (runs := runs) program body frame []
        (flagState 1) .terminate) = .aborted :=
  ⟨rfl, rfl, rfl⟩

end GuardMutation
