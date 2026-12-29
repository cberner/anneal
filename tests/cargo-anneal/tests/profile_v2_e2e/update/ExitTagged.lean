-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ExitTerminal

namespace Update.Machine.Caller.ReturnSlot
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable [runs : RunWatch]

-- The optional final check may reject a run but cannot substitute
-- different caller memory or a different returned value.
private theorem ending (p : Program) (s t : StateTb) (out : Out)
    (check : Option (MirTy × Val × TbTagVal)) :
    Reports Prod.fst (some out) (tbEndRun p s check (.returned out) t) := by
  cases runs with
  | mk watch =>
    cases watch with
    | false => exact ⟨_, rfl, rfl⟩
    | true =>
      unfold tbEndRun
      dsimp only
      split
      · exact ⟨_, rfl, rfl⟩
      exact True.intro

theorem tag (p : Program) (bmeta : TbTypeMeta) (body : Body) (bb : BasicBlock)
    (f : FrameTb) (s : StateTb) (panic : PanicStrategy) (localP over : Bool)
    (term : bb.terminator = .return_) :
    Reports Prod.fst (readTb f s body)
      (evalTerminatorTb p bmeta body bb f [] s panic localP over) := by
  unfold evalTerminatorTb
  rw [term]
  dsimp only
  split
  · exact True.intro
  unfold readTb
  cases Trusted.MirSemantics.getElem? body.locals 0 with
  | none => exact True.intro
  | some ty =>
    dsimp only
    cases tbReadRetLocal s ty f with
    | error => exact True.intro
    | ok pair =>
      obtain ⟨v, t, u⟩ := pair
      dsimp only
      cases tbExitFrameAndClean u f.frameId f.frame.locals with
      | error => exact True.intro
      | ok final =>
        dsimp only
        apply checked
        apply checked
        split
        · exact True.intro
        exact ending _ _ _ _ _

end Update.Machine.Caller.ReturnSlot
