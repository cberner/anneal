-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import StackCallTb

namespace Update.Machine.Caller.Stack
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

section
-- After popping the callee, retain the caller and every older
-- frame. This covers adapters which immediately push another call.
variable {progMeta : TbProgramMeta} {p : Program} {body : Body}
    {bb : BasicBlock} {f caller : FrameTb} {rest : List FrameTb}
    {st : StateTb}

theorem keepEvalReturnToCallerTb (aborts : p.panicStrategy = .abort) :
    Saved (rest.length + 1) (evalReturnToCallerTb progMeta p body bb f caller
      rest st) := by
  unfold evalReturnToCallerTb
  -- Inspect the returning frame before dispatching an adapter.
  -- Keep the result checks local to the operation that uses them.
  apply branch
  · exact .fault
  rcases Trusted.MirSemantics.getElem? body.locals 0 with _ | ty <;>
    try exact .fault
  dsimp only
  rcases tbReadRetLocal st ty f with _ | ⟨v, tag, s⟩ <;> try exact .fault
  dsimp only
  rcases tbExitFrameAndClean s f.frameId f.frame.locals with _ | s' <;>
    try exact .fault
  dsimp only
  apply branch
  · exact .fault
  split
  · exact .fault
  rename_i s'' t' ret
  clear ret
  rcases f.frame.retDst? with _ | dst <;> try exact .fault
  rcases f.frame.retTarget? with _ | target <;> try exact .fault
  rcases activeFrameBody p caller.frame with _ | cb <;> try exact .fault
  dsimp only
  rcases Trusted.MirSemantics.getElem? cb.basicBlocks caller.frame.blockIdx with
    _ | site <;> try exact .fault
  rcases Trusted.MirSemantics.getElem? cb.locals dst.localId with
    _ | dstTy <;> try exact .fault
  apply branch
  · exact .fault
  cases caller.pending
  · repeat' first | exact .fault | exact .step (Nat.le_refl _) | dsimp only | split
  dsimp only
  cases site.terminator <;> try exact .fault
  rename_i via _ _ _ _ _
  cases via <;> try exact .fault
  case' optionNoneOr | prefixCount | mappedSum | windowsAll =>
    cases v <;> try exact .fault
  all_goals repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | apply carry
    | exact keepFinishCallbackTb
    | exact keepResumeEditTb
    | exact keepAdvanceWindowsTb
    | exact keepAdvanceCollectTb
    | exact keepAdvancePathTb
    | exact keepAdvanceExtendTb
    | exact keepAdvancePrefixCountTb
    | exact keepResumeMappedSumTb aborts
    | apply branch
    | dsimp only
    | split

end

section
variable {p : Program} {t : TbTypeMeta} {b : Body} {f : FrameTb}
    {rest : List FrameTb} {s : StateTb} {op : StatementKind}

private theorem statement : Tagged (rest.length + 1)
    (evalStatementTb t b f rest s op) := by
  have motion := taggedMotion t b f rest s op
  generalize (evalStatementTb t b f rest s op) = res at motion ⊢
  cases motion with
  | failed => exact .fault
  | advanced slots _ => exact .step (by rw [slots]; exact Nat.le_refl _)

-- Keep the terminal memory throughout callback return. Discard it
-- only at the entry point to the public transition function.
theorem withState (facts : TbProgramMeta) (aborts : p.panicStrategy = .abort)
    (x : StateTb) :
    Step (fun a : StateTb => a.frames.length)
      (fun t : TerminalOut × StateTb => t.1) x.frames.length
      (evalStepTbWithState p facts 0 x) := by
  unfold evalStepTbWithState
  cases x.frames with
  | nil => exact True.intro
  | cons frame callers =>
    dsimp only
    split
    · exact True.intro
    split
    · exact True.intro
    split
    · exact pushed (carry statement)
    split
    · split
      · exact pushed (keepEvalCallTb aborts)
      · exact pushed (keepEvalCallTb aborts)
      · exact pushed (keepEvalCallTb aborts)
      · exact pushed (carry keepEvalVtableCallTb)
      · exact pushed (carry keepEvalCallIndirectTb)
      · cases callers with
        | nil => exact single
        | cons caller tail => exact popped (keepEvalReturnToCallerTb aborts)
      · apply pushed
        apply keepEvalTerminatorTb aborts
        intro bad
        contradiction
    · exact True.intro

theorem tagged (facts : TbProgramMeta) (aborts : p.panicStrategy = .abort)
    (x : StateTb) : Step (fun a : StateTb => a.frames.length)
      (fun t => t) x.frames.length (evalStepTbWith p facts 0 x) := by
  have ok := withState facts aborts x
  unfold evalStepTbWith
  cases eq : evalStepTbWithState p facts 0 x with
  | done out =>
    cases out
    rw [eq] at ok
    exact ok
  | _ => rw [eq] at ok; exact ok

theorem borrows (id : Nat) : Sound (Machine.borrows id) :=
  tagged (p := { WriteMir.program with entryDefId := id }) WriteMir.tbProgramMeta rfl

end

end Update.Machine.Caller.Stack
