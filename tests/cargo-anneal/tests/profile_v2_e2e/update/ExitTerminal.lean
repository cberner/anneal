-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ExitSpec

namespace Update.Machine.Caller.ReturnSlot
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ α : Type}

-- Unlike a step to a caller, this return cannot continue. The read
-- may still be followed by a failure (for instance, an invalid loan).
def Reports (output : α → TerminalOut) (r : Option Out) :
    StepResult σ α → Prop
  | .step _ => False
  | .fault _ => True
  | .done v => ∃ out, output v = .returned out ∧ r = some out

theorem checked {output : α → TerminalOut} {r : Option Out}
    {v : StepResult σ α} {c : Prop} [Decidable c] {k : FaultKind}
    (h : Reports output r v) : Reports output r (if c then .fault k else v) := by
  split
  · exact True.intro
  exact h

theorem seq (body : Body) (bb : BasicBlock) (f : FrameState)
    (m : MemoryState) (cm : CallerMemory) (panic : PanicStrategy) (localP over : Bool)
    (term : bb.terminator = .return_) :
    Reports (fun u => u) (read f m cm body)
      (evalTerminatorV2 body bb f m cm panic localP over) := by
  unfold evalTerminatorV2
  rw [term]
  dsimp only
  split
  · exact True.intro
  unfold read
  cases ty : Trusted.MirSemantics.getElem? body.locals 0 with
  | none => exact True.intro
  | some t =>
    dsimp only
    unfold localZero
    cases Trusted.MirSemantics.getElem? f.locals 0 with
    | none => exact True.intro
    | some a =>
      cases a <;> try exact True.intro
      case immediate v =>
        cases v with
        | none => exact True.intro
        | some ret =>
          dsimp only
          exact checked (checked ⟨_, rfl, rfl⟩)
      case indirect p =>
        dsimp only
        cases loadIndirectV2 m t p with
        | error => exact True.intro
        | ok v =>
          cases v with
          | none => exact True.intro
          | some ret =>
            dsimp only
            exact checked (checked ⟨_, rfl, rfl⟩)

end Update.Machine.Caller.ReturnSlot
