-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import StackFloor

namespace Update.Machine.Caller.Stack
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

section
-- A successful dispatch pushes a callee. An error during setup
-- may stop the call, but it cannot fabricate a public return.
variable {body calleeBody : Body} {frame : FrameState}
    {mem mem1 : MemoryState} {callerMem : CallerMemory}
    {panicStrategy : PanicStrategy} {unwind : UnwindAction}
    {hasLocalPanicHandler : Bool} {callers : List FrameState} {callee : DefId}
    {typedArgs : List (MirTy × Val)} {locals1 : List LocalSlot} {dst : Place}
    {target : Option BasicBlockId} {admitCallee : Program → Body → Bool}
    {p : Program} {args : List Operand} {abi : CallAbi} {func : Operand}
    {traitId slotIdx : Nat}

theorem keepEvalSingleFrameUnwindPanicV2 :
    Plain 1 (evalSingleFrameUnwindPanicV2 body frame mem callerMem
      panicStrategy unwind hasLocalPanicHandler) := by
  unfold evalSingleFrameUnwindPanicV2
  repeat' first
    | exact .fault
    | exact .done True.intro
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | apply branch
    | dsimp only
    | split

theorem keepEnterCalleeV2 :
    Plain (callers.length + 1) (enterCalleeV2 frame callers callerMem callee
      calleeBody typedArgs locals1 mem1 dst target) := by
  unfold enterCalleeV2
  repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | apply branch
    | dsimp only
    | split

theorem keepEvalCallWithV2 :
    Plain (callers.length + 1) (evalCallWithV2 admitCallee p body frame
      callers mem callerMem callee args dst target unwind) := by
  unfold evalCallWithV2
  repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | apply branch
    | dsimp only
    | split

theorem keepEvalCallV2 :
    Plain (callers.length + 1) (evalCallV2 p body frame callers mem callerMem
      callee args dst target unwind) := by
  unfold evalCallV2
  repeat' first
    | exact .fault
    | exact keepEvalCallWithV2
    | apply branch
    | dsimp only
    | split

theorem keepEvalCallIndirectV2 :
    Plain (callers.length + 1) (evalCallIndirectV2 p body frame callers mem
      callerMem abi func args dst target unwind) := by
  unfold evalCallIndirectV2
  repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | apply branch
    | dsimp only
    | split

theorem keepEvalVtableCallV2 :
    Plain (callers.length + 1) (evalVtableCallV2 p body frame callers mem
      callerMem traitId slotIdx args dst target unwind) := by
  unfold evalVtableCallV2
  repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | apply branch
    | dsimp only
    | split

end

section
-- Only a return terminator can finish the outer invocation.
-- Other terminators preserve the frame before reattachment.
variable {body : Body} {bb : BasicBlock} {frame : FrameState}
    {mem : MemoryState} {callerMem : CallerMemory}
    {panicStrategy : PanicStrategy}
    {hasLocalPanicHandler overflowChecks : Bool}

theorem keepEvalTerminatorV2 (other : bb.terminator ≠ .return_) :
    Plain 1 (evalTerminatorV2 body bb frame mem callerMem panicStrategy
      hasLocalPanicHandler overflowChecks) := by
  unfold evalTerminatorV2
  split
  all_goals try contradiction
  all_goals repeat' first
    | exact .fault
    | exact .done True.intro
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | exact keepEvalSingleFrameUnwindPanicV2
    | apply branch
    | dsimp only
    | split

end

end Update.Machine.Caller.Stack
