-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedFrame
import PageInputSpec

namespace SharedCall
open SharedHeap Trusted.MirAst Trusted.MirSemantics TbTrace Anneal.MirWp

abbrev pointer (id : Nat) : PtrVal := ⟨some id, 0, .isize⟩

abbrev typedArgs (id : Nat) (obj : MirTy) (index : Option Nat) : List (MirTy × Val) :=
  (.ref .shared obj, .ptr (pointer id)) :: match index with
    | none => []
    | some n => [(SharedUse.usize, Spec.word n)]

abbrev argTags (t : Nat) (index : Option Nat) : TbTrace.Tags :=
  tag t :: match index with
    | none => []
    | some _ => [.none]

variable {s : StateTb} {x : Loans} {t id size : Nat}

-- Both root entry and nested calls protect the receiver with a fresh tag.
theorem receiver (obj : MirTy)
    (rules : Rules) (valid : Valid s.mem x) (found : Found s.mem id size)
    (known : x.known id t) (layout : tbPointeeSize obj none none = some size) :
    ∃ tree y, Valid s.mem y ∧ Active x y id ∧
      miriBeginFrame x.tree x.frame = .ok tree ∧
      tbReborrowVal { x.apply s with
          nextFrameId := x.frame + 1, tbState := tree } (some x.frame)
        .fnEntry true (.ref .shared obj) (.ptr (pointer id)) (tag t)
        {} none [] [] = .ok (y.apply s, tag x.next) := by
  let ⟨tree, y, start, borrow, frame, fresh, ok, active⟩ :=
    rules.beginCall s.mem x valid id size found t 0 size true known
      (Nat.le_of_eq (Nat.zero_add _))
  let opened := { x.apply s with nextFrameId := x.frame + 1, tbState := tree }
  refine ⟨tree, y, ok, active, start, ?_⟩
  change tbReborrowVal opened (some x.frame) .fnEntry true
      (.ref .shared obj) (.ptr (pointer id)) (tag t) {} none [] [] =
      .ok (y.apply s, tag x.next)
  change (match tbPointeeSize obj none none with
      | none => Except.error FaultKind.unsupported
      | some n => tbReborrowOnePtr opened (some x.frame) .fnEntry true
          .shared false (pointer id) (tag t) {} n) = _
  rw [layout]
  dsimp only [tbReborrowOnePtr, opened, Loans.apply, pointer, tag,
      tbExtractPtrTag?]
  rw [show (0 : UInt64).toNat = 0 from rfl, borrow]
  dsimp only
  rw [Nat.beq_refl, frame, fresh]
  rfl

-- The optional index carries no provenance and consumes no tag.
theorem retag (obj : MirTy) (index : Option Nat)
    (rules : Rules) (valid : Valid s.mem x) (found : Found s.mem id size)
    (known : x.known id t) (layout : tbPointeeSize obj none none = some size) :
    ∃ tree y, Valid s.mem y ∧ Active x y id ∧
      miriBeginFrame x.tree x.frame = .ok tree ∧
      tbRetagParamsLoop {} { x.apply s with
          nextFrameId := x.frame + 1, tbState := tree } (some x.frame) 1
        (argTypes (typedArgs id obj index)) (argValues (typedArgs id obj index))
        (argTags t index) [] = .ok (y.apply s, argTags x.next index) := by
  let ⟨tree, y, ok, active, start, step⟩ :=
    receiver (s := s) obj rules valid found known layout
  refine ⟨tree, y, ok, active, start, ?_⟩
  dsimp only [typedArgs, argTypes, argValues, argTags]
  rw [tbRetagParamsLoop]
  dsimp only [lookupLocalFacts, lookupPointeeSize]
  rw [step]
  cases index <;> rfl

-- Suspend the caller after evaluating the operands so that moved arguments
-- stay uninitialized. Only the callee receives the new protected tag.
theorem dispatch {actuals : List (MirTy × Val)}
    {before after : TbTrace.Tags} {tree : MiriTbState} {y : Loans}
    {prog : Program} {mi : TbProgramMeta} {f : FrameTb} {rest : List FrameTb}
    {callerBody callee : Body} {bb : BasicBlock} {calleeIdx dst target : Nat}
    {args : List Operand} {aa : UnwindAction} {dstTy retTy : MirTy}
    {xs : Slots} {ts : TbTrace.Tags} {old : Option Val}
    (same : x.apply s = s)
    (head : s.frames = f :: rest)
    (body : activeFrameBody prog f.frame = some callerBody)
    (block : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      f.frame.blockIdx = some bb)
    (last : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .call calleeIdx args ⟨dst, []⟩ (some target) aa)
    (unwind : callUnwindAllowedV2 prog.panicStrategy aa = true)
    (place : (!moveDefinitelyDisjoint args ⟨dst, []⟩ ||
      callInPlaceArgsV2 f.frame.locals args ||
      localIsIndirectV2 f.frame.locals dst) = false)
    (dest : Trusted.MirSemantics.getElem? callerBody.locals dst = some dstTy)
    (lookup : Trusted.MirSemantics.getElem? prog.bodies calleeIdx = some callee)
    (admitted : bodyCallAdmittedTb callee = true)
    (raw : bodyHasRawPtrLocalTb callee = false)
    (heap : callee.locals.any tyHasHeapHandleTb = false)
    (vt : prog.vtables = []) (cvt : callee.vtables = [])
    (ret : Trusted.MirSemantics.getElem? callee.locals 0 = some retTy)
    (matchRet : MirTy.beq retTy dstTy = true)
    (actual : evalArgOperandsTb callerBody.locals f.frame.locals f.localTags
      s args = .ok (actuals, before, xs, ts, s))
    (live : Trusted.MirSemantics.getElem? xs dst = some (.immediate old))
    (metadata : lookupBodyTbMeta calleeIdx callee.tbMeta mi.bodyMeta = {})
    (params : (callee.locals.drop 1).take callee.argumentCount =
      argTypes actuals)
    (typed : typedArgsMatchV2 actuals
      (argTypes actuals) = true)
    (check : checkArgsMatchV2 (argValues actuals)
      (argTypes actuals) = true)
    (refs : entryRefsValidTb {} s.mem 1 (argTypes actuals)
      (argValues actuals) [] = true)
    (owns : ownedTreeOkWithVTablesV2 [] s.mem (argTypes actuals)
      (argValues actuals) = true)
    (spans : spansPairwiseDisjoint (tbEntryValueSpans {} s.mem 1
      (argTypes actuals) (argValues actuals) []) =
      true)
    (start : miriBeginFrame x.tree x.frame = .ok tree)
    (retagged : tbRetagParamsLoop {} { x.apply s with
          nextFrameId := x.frame + 1, tbState := tree } (some x.frame) 1
        (argTypes actuals) (argValues actuals) before [] =
        .ok (y.apply s, after)) :
    evalStepTbWith prog mi 0 s = .step (SharedFrame.first s
        ⟨x.frame, some ⟨dst, []⟩, some target,
          { f with
            frame := { f.frame with locals := xs },
            localTags := ts } :: rest⟩
        y calleeIdx callee (argValues actuals)
        after) := by
  have atEnd : Trusted.MirSemantics.getElem? bb.statements
      bb.statements.length = none := by
    induction bb.statements with
    | nil => rfl
    | cons _ _ ih => exact ih
  have fid : s.nextFrameId = x.frame := congrArg StateTb.nextFrameId same.symm
  have tb : s.tbState = x.tree := congrArg StateTb.tbState same.symm
  rw [same] at retagged
  simp only [evalStepTbWith, evalStepTbWithState, head, body, block, atEnd,
    last, Nat.beq_refl, ite_prop_true True.intro, term, evalCallTb,
    evalCallWithTb, unwind, List.isEmpty, Bool.not_true, Bool.false_or,
    place, dest, lookup,
    admitted, raw, heap, vt, cvt, Bool.false_and, Bool.true_and, Bool.true_or,
    ite_bool_false (b := false) rfl, ret, matchRet, actual, live]
  simp only [enterCalleeTb, vt, Bool.not_true, Bool.false_or,
    ite_bool_false (b := false) rfl, metadata, params, typed, check, refs,
    owns, spans, Bool.and_false, fid, tb, start, retagged]
  rfl

end SharedCall
