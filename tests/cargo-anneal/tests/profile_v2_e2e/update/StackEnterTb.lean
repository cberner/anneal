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
-- Entering a callee pushes a frame. Bypassing an optional
-- callback still keeps the continuation of the active frame.
variable {progMeta : TbProgramMeta} {p : Program} {f : FrameTb}
    {rest : List FrameTb} {st1 st : StateTb} {callee : DefId}
    {calleeBody body cb : Body} {typedArgs args : List (MirTy × Val)}
    {argTags : List TbTagVal} {dst : Place} {dstTy : MirTy} {result : Val}
    {tag envTag : TbTagVal}

theorem keepEnterCalleeTb {target : Option BasicBlockId} :
    Tagged (rest.length + 1) (enterCalleeTb progMeta p f rest st1 callee
      calleeBody typedArgs argTags dst target) := by
  unfold enterCalleeTb
  repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | apply branch
    | dsimp only
    | split

theorem keepFinishCallbackTb {target : BasicBlockId} :
    Tagged (rest.length + 1) (finishCallbackTb body f rest st dst dstTy target
      result tag) := by
  unfold finishCallbackTb
  repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | apply branch
    | dsimp only
    | split

theorem keepEvalOptionMapTb {target : BasicBlockId} :
    Tagged (rest.length + 1) (evalOptionMapTb progMeta p body f rest st callee
      cb args dst dstTy target) := by
  unfold evalOptionMapTb
  repeat' first
    | exact .fault
    | exact keepEnterCalleeTb
    | exact keepFinishCallbackTb
    | apply branch
    | dsimp only
    | split

theorem keepEvalNoneOrTb {target : BasicBlockId} :
    Tagged (rest.length + 1) (evalNoneOrTb progMeta p body f rest st callee cb
      args tag envTag dst dstTy target) := by
  unfold evalNoneOrTb
  repeat' first
    | exact .fault
    | exact keepEnterCalleeTb
    | exact keepFinishCallbackTb
    | apply branch
    | dsimp only
    | split

theorem keepEvalLeaseMapTb {target : BasicBlockId} :
    Tagged (rest.length + 1) (evalLeaseMapTb progMeta p body f rest st callee
      cb args tag dst dstTy target) := by
  unfold evalLeaseMapTb
  repeat' first
    | exact .fault
    | exact keepEnterCalleeTb
    | exact keepFinishCallbackTb
    | apply branch
    | dsimp only
    | split

end

section
-- This restriction matters. A program built with unwinding can
-- skip more than one caller while looking for a cleanup block.
variable {p : Program} {body : Body} {f : FrameTb} {rest : List FrameTb}
    {st : StateTb} {unwind : UnwindAction} {bb : BasicBlock}

theorem keepEvalUnwindPanicTb (aborts : p.panicStrategy = .abort) :
    Saved (rest.length + 1) (evalUnwindPanicTb p body f rest st unwind) := by
  unfold evalUnwindPanicTb
  rw [aborts]
  cases unwind <;> split <;> first | exact .fault | exact .done True.intro

theorem keepEvalUnwindResumeTb (aborts : p.panicStrategy = .abort) :
    Saved (rest.length + 1) (evalUnwindResumeTb p bb f rest st) := by
  unfold evalUnwindResumeTb
  rw [aborts]
  split <;> exact .fault

end

section
-- The outer return is handled separately. A step delegated to
-- the ordinary interpreter must restore the saved tagged frames.
variable {p : Program} {tmeta : TbTypeMeta} {body : Body} {bb : BasicBlock}
    {f : FrameTb} {rest : List FrameTb} {st : StateTb}
    {panicStrategy : PanicStrategy}
    {hasLocalPanicHandler overflowChecks : Bool}

theorem keepEvalTerminatorTb (aborts : p.panicStrategy = .abort)
    (other : bb.terminator ≠ .return_) :
    Saved (rest.length + 1) (evalTerminatorTb p tmeta body bb f rest st
      panicStrategy hasLocalPanicHandler overflowChecks) := by
  unfold evalTerminatorTb
  dsimp only
  split
  all_goals try contradiction
  all_goals repeat' first
    | exact .fault
    | exact .done True.intro
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | apply carry
    | exact keepEvalUnwindPanicTb aborts
    | exact keepEvalUnwindResumeTb aborts
    | apply branch
    | dsimp only
    | split

end

end Update.Machine.Caller.Stack
