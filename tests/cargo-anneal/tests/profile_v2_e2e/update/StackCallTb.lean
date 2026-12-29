-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import StackMapTb
import StackEditTb

namespace Update.Machine.Caller.Stack
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

section
-- Reserve, extend and sum can propagate panics on error. Use
-- the abort policy to exclude a multi-frame unwind in each case.
variable {progMeta : TbProgramMeta} {p : Program} {body cb : Body}
    {f : FrameTb} {rest : List FrameTb} {st : StateTb} {callee : DefId}
    {dst : Place} {exit target : BasicBlockId} {pending : IteratorFoldTb}
    {args : List Operand} {typed : List (MirTy × Val)} {tags : List TbTagVal}
    {dstTy : MirTy} {unwind : UnwindAction} {value : ScalarVal}

theorem keepAdvanceCollectTb :
    Tagged (rest.length + 1) (advanceCollectTb progMeta p body f rest st
      callee cb dst exit pending) := by
  unfold advanceCollectTb
  repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | exact keepEnterCalleeTb
    | apply branch
    | dsimp only
    | split

theorem keepStartCollectTb (aborts : p.panicStrategy = .abort) :
    Saved (rest.length + 1) (startCollectTb progMeta p body f rest st callee
      cb args typed tags dst dstTy exit unwind) := by
  unfold startCollectTb
  repeat' first
    | exact .fault
    | apply carry
    | exact keepAdvanceCollectTb
    | exact keepEvalUnwindPanicTb aborts
    | apply branch
    | dsimp only
    | split

theorem keepAdvanceExtendTb :
    Tagged (rest.length + 1) (advanceExtendTb progMeta p body f rest st callee
      cb dst exit pending) := by
  unfold advanceExtendTb
  repeat' first
    | exact .fault
    | exact keepEnterCalleeTb
    | exact keepFinishCallbackTb
    | apply branch
    | dsimp only
    | split

theorem keepStartExtendTb (aborts : p.panicStrategy = .abort) :
    Saved (rest.length + 1) (startExtendTb progMeta p body f rest st callee cb
      args typed tags dst dstTy exit unwind) := by
  -- Split the argument shapes before the operational cases. Bind
  -- the receiver facts once so eliminating the typed arguments
  -- does not duplicate the call in the proof.
  unfold startExtendTb
  dsimp only
  generalize tbCoreRecvFacts (lookupBodyTbMeta f.frame.defId body.tbMeta
    progMeta.bodyMeta) args typed = facts
  rcases typed with _ | ⟨⟨recv, ptr⟩, tail⟩ <;> try exact .fault
  cases recv <;> try exact .fault
  rename_i mu target
  cases mu <;> try exact .fault
  cases target <;> try exact .fault
  cases ptr <;> try exact .fault
  rcases tail with _ | ⟨⟨ty, map⟩, tail⟩ <;> try exact .fault
  cases map <;> try exact .fault
  rename_i fields
  rcases fields with _ | ⟨bounds, rest⟩ <;> try exact .fault
  cases bounds <;> try exact .fault
  rcases rest with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try exact .fault
  cases tail <;> try exact .fault
  rcases tags with _ | ⟨_, _ | ⟨env, tail⟩⟩ <;> try exact .fault
  cases env <;> try exact .fault
  rename_i parts
  rcases parts with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try exact .fault
  cases tail <;> try exact .fault
  cases facts <;> try exact .fault
  rcases cb.locals with _ | ⟨_, _ | ⟨arg, _⟩⟩ <;> try exact .fault
  cases arg <;> try exact .fault
  dsimp only
  repeat' first
    | exact .fault
    | apply carry
    | exact keepEvalUnwindPanicTb aborts
    | exact keepAdvanceExtendTb
    | apply branch
    | dsimp only
    | split

theorem keepResumeMappedSumTb (aborts : p.panicStrategy = .abort) :
    Saved (rest.length + 1) (resumeMappedSumTb progMeta p body f rest st
      callee cb dst dstTy target unwind pending value) := by
  unfold resumeMappedSumTb
  repeat' first
    | exact .fault
    | apply carry
    | exact keepEvalUnwindPanicTb aborts
    | exact keepAdvanceMappedSumTb
    | exact keepAdvanceBorrowedMapTb
    | apply branch
    | dsimp only
    | split

end

section
-- Cover the complete dispatch table, including calls through
-- function pointers and virtual methods.
variable {admitted : Body → Bool} {progMeta : TbProgramMeta} {p : Program}
    {callerBody : Body} {f : FrameTb} {rest : List FrameTb} {st : StateTb}
    {callee : DefId} {args : List Operand} {dst : Place}
    {target : Option BasicBlockId} {unwind : UnwindAction}
    {via : Option CallVia} {traitId slotIdx : Nat} {abi : CallAbi}
    {func : Operand}

theorem keepEvalCallWithTb (aborts : p.panicStrategy = .abort) :
    Saved (rest.length + 1) (evalCallWithTb admitted progMeta p callerBody f
      rest st callee args dst target unwind via) := by
  unfold evalCallWithTb
  repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | apply carry
    | exact keepEnterCalleeTb
    | exact keepFinishCallbackTb
    | exact keepEvalOptionMapTb
    | exact keepStartEditTb
    | exact keepEvalNoneOrTb
    | exact keepEvalLeaseMapTb
    | exact keepStartChildChainTb
    | exact keepStartMapNextTb
    | exact keepEvalWindowsAllTb
    | exact keepStartPathTb
    | exact keepStartCollectTb aborts
    | exact keepStartExtendTb aborts
    | exact keepStartMappedSumTb
    | exact keepAdvancePrefixCountTb
    | apply branch
    | dsimp only
    | split

theorem keepEvalCallTb (aborts : p.panicStrategy = .abort) :
    Saved (rest.length + 1) (evalCallTb progMeta p callerBody f rest st callee
      args dst target unwind via) := by
  unfold evalCallTb
  repeat' first
    | exact .fault
    | exact keepEvalCallWithTb aborts
    | apply branch
    | dsimp only
    | split

theorem keepEvalVtableCallTb :
    Tagged (rest.length + 1) (evalVtableCallTb progMeta p callerBody f rest st
      traitId slotIdx args dst target unwind) := by
  unfold evalVtableCallTb
  repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | apply branch
    | dsimp only
    | split

theorem keepEvalCallIndirectTb :
    Tagged (rest.length + 1) (evalCallIndirectTb progMeta p callerBody f rest
      st abi func args dst target unwind) := by
  unfold evalCallIndirectTb
  repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | apply branch
    | dsimp only
    | split

end

end Update.Machine.Caller.Stack
