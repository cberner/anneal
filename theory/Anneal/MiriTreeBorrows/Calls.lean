-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MiriTreeBorrows.Steps

public section

/-! Calls of functions of the crate, and their returns. -/

namespace Anneal.MiriTreeBorrows.Calls

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp Anneal.MirWp.V2Memory.Internal
open Anneal.MiriTreeBorrows.Steps

section

variable {p : Program} {progMeta : TbProgramMeta} {body calleeBody : Body}
  {bb : BasicBlock} {f : FrameTb} {rest : List FrameTb}
  {s s' st1 st2 st3 : StateTb} {ls1 ls2 : List LocalSlot}
  {ts1 ts2 : List TbTagVal} {ty : MirTy} {d : LocalId}
  {target : BasicBlockId}

/-- What `evalCallTb` checks without looking at the arguments. -/
structure Callable (p : Program) (body calleeBody : Body) (f : FrameTb)
    (rest : List FrameTb) (callee : DefId) (args : List Operand) (d : LocalId)
    (unwind : UnwindAction) (ty : MirTy) : Prop where
  unwinds : callUnwindAllowedV2 p.panicStrategy unwind = true
  place : (!(Place.mk d []).projection.isEmpty ||
    !moveDefinitelyDisjoint args ⟨d, []⟩ ||
    callInPlaceArgsV2 f.frame.locals args ||
    localIsIndirectV2 f.frame.locals d) = false
  dst : Trusted.MirSemantics.getElem? body.locals d = some ty
  callee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody
  admitted : (!bodyCallAdmittedTb calleeBody ||
    (bodyHasRawPtrLocalTb calleeBody && (f :: rest).any (fun fr =>
      match Trusted.MirSemantics.getElem? p.bodies fr.frame.defId with
      | some b => tbArcViewConflict b calleeBody true
      | none => true))) = false
  vtables : (!((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
      vtableDescListBeq calleeBody.vtables p.vtables) ||
    (bodyHasRawPtrLocalTb calleeBody && vtablesHaveHeapHandleTb p.vtables) ||
    (calleeBody.locals.any tyHasHeapHandleTb && (f :: rest).any (fun fr =>
      match Trusted.MirSemantics.getElem? p.bodies fr.frame.defId with
      | some b => bodyHasRawPtrLocalTb b && handlesClosedTb calleeBody b
      | none => true))) = false
  ret : Trusted.MirSemantics.getElem? calleeBody.locals 0 = some ty

/-- The frame of a function that starts. -/
noncomputable abbrev calleeFrame (calleeBody : Body) (callee : DefId)
    (fid : Nat) (vals : List Val) (tags : List TbTagVal) (d : LocalId)
    (target : BasicBlockId) : FrameTb :=
  { frameId := fid
    frame := {
      defId := callee, blockIdx := 0, stmtIdx := 0
      locals := initLocalsLoop calleeBody vals 0 calleeBody.locals
      retDst? := some ⟨d, []⟩, retTarget? := some target }
    localTags := tbInitCallLocalTags calleeBody.argumentCount tags 0
      calleeBody.locals }

/-- `tbRefsValidList` of one more argument, which has no nested references. -/
theorem refs_valid {tmeta : TbTypeMeta} {m : MemoryState} {i : Nat} {v : Val}
    {tys : List MirTy} {vs : List Val} {vtables : List VTableDesc}
    (h : refsValidInMemTb m ty v (lookupLocalFacts i tmeta.localFacts)
      (lookupPointeeSize i tmeta.pointeeSizes) vtables
      tmeta.structFieldFacts = .ok ())
    (hty : Nat.ble (tyRefNestDepthTb ty) 1 = true)
    (hloan : isCursorLoanRefTb ty = false)
    (hrest : tbRefsValidList tmeta m (i + 1) tys vs vtables = true) :
    tbRefsValidList tmeta m i (ty :: tys) (v :: vs) vtables = true := by
  change ((match refsValidInMemTb m ty v (lookupLocalFacts i tmeta.localFacts)
      (lookupPointeeSize i tmeta.pointeeSizes) vtables tmeta.structFieldFacts
      with
    | .ok () =>
      if Nat.ble (tyRefNestDepthTb ty) 1 then true
      else match tbEntryNestedRefsValid m ty v with
        | .ok () => true
        | .error _ => false
    | .error _ => false) &&
      (!isCursorLoanRefTb ty || _) &&
      tbRefsValidList tmeta m (i + 1) tys vs vtables) = true
  rw [h, hrest, hloan]
  dsimp only
  rw [hty]
  rfl

theorem call [RunWatch] {callee : DefId} {args : List Operand}
    {unwind : UnwindAction}
    {typed : List (MirTy × Val)} {tags tags' : List TbTagVal}
    {slot : Option Val} {tb : MiriTbState} {params : List MirTy}
    {vals : List Val} (h : Cursor p s f rest body bb)
    (hend : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx = none)
    (hlen : Nat.beq f.frame.stmtIdx bb.statements.length = true)
    (hterm : bb.terminator = .call callee args ⟨d, []⟩ (some target) unwind)
    (hcall : Callable p body calleeBody f rest callee args d unwind ty)
    (hparams : (calleeBody.locals.drop 1).take calleeBody.argumentCount =
      params)
    (hargs : evalArgOperandsTb body.locals f.frame.locals f.localTags s args =
      .ok (typed, tags, ls1, ts1, st1))
    (hslot : Trusted.MirSemantics.getElem? ls1 d = some (.immediate slot))
    (hvals : argValues typed = vals)
    (htyped : typedArgsMatchV2 typed params = true)
    (hmatch : checkArgsMatchV2 vals params = true)
    (hvalid : entryRefsValidTb (lookupBodyTbMeta callee calleeBody.tbMeta
      progMeta.bodyMeta) st1.mem 1 params vals p.vtables = true)
    (hdisjoint : spansPairwiseDisjoint (tbEntryValueSpans (lookupBodyTbMeta
      callee calleeBody.tbMeta progMeta.bodyMeta) st1.mem 1 params vals
        p.vtables) = true)
    (howned : ownedTreeOkWithVTablesV2 p.vtables st1.mem params vals = true)
    (hbegin : miriBeginFrame st1.tbState st1.nextFrameId = .ok tb)
    (hretag : tbRetagParamsLoop (lookupBodyTbMeta callee calleeBody.tbMeta
      progMeta.bodyMeta)
        { st1 with nextFrameId := st1.nextFrameId + 1, tbState := tb }
        (some st1.nextFrameId) 1 params vals tags p.vtables =
          .ok (st3, tags'))
    (hpush : tbPushBody calleeBody st3
      (calleeFrame calleeBody callee st1.nextFrameId vals tags' d target ::
        { f with
          frame := { f.frame with locals := ls1 }
          localTags := ts1 } :: rest) = .step s') :
    evalStepTbWith p progMeta 0 s = .step s' := by
  have hstep : evalStepTbWithState p progMeta 0 s = evalCallTb
      progMeta p body f rest s callee args ⟨d, []⟩ (some target) unwind := by
    unfold evalStepTbWithState
    rw [h.frames]
    dsimp only
    rw [h.active]
    dsimp only
    rw [h.block]
    dsimp only
    rw [hend, hlen, hterm]
    rfl
  refine of_state (hstep.trans ?_)
  unfold evalCallTb evalCallWithTb
  dsimp only
  rw [hcall.unwinds]
  dsimp only
  rw [ite_bool_false hcall.place, hcall.dst, hcall.callee]
  dsimp only
  refine (ite_bool_false hcall.admitted).trans ?_
  refine (ite_bool_false hcall.vtables).trans ?_
  rw [hcall.ret]
  dsimp only
  dsimp only [Option.isNone, Option.isSome]
  rw [mirTy_beq_refl, ite_false_of (fun h => nomatch h), hargs]
  dsimp only
  rw [hslot]
  dsimp only
  change _ = tbContinueStep (.step s')
  refine congrArg tbContinueStep ?_
  unfold enterCalleeTb
  dsimp only
  rw [hparams, hvals, htyped, hmatch, ite_false_of (fun h => nomatch h)]
  refine (ite_bool_false ?_).trans ?_
  · rw [hvalid, howned, hdisjoint, Bool.not_true, Bool.and_false]
    rfl
  rw [hbegin]
  dsimp only
  rw [hretag]
  exact hpush

/-- The return of such a call. -/
theorem return_to [RunWatch] {caller : FrameTb} {callerBody : Body}
    {callerBb : BasicBlock}
    {callee : DefId} {args : List Operand} {unwind : UnwindAction} {v : Val}
    {tag tag' : TbTagVal} {slot : Option Val} (h : Cursor p s f (caller :: rest)
      body bb)
    (hend : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx = none)
    (hlen : Nat.beq f.frame.stmtIdx bb.statements.length = true)
    (hterm : bb.terminator = .return_) (hcleanup : bb.cleanup = false)
    (hty : Trusted.MirSemantics.getElem? body.locals 0 = some ty)
    (hread : tbReadRetLocal s ty f = .ok (v, tag, st1))
    (hexit : tbExitFrameAndClean st1 f.frameId f.frame.locals = .ok st2)
    (hvalid : entryRefsValidTb (lookupBodyTbMeta f.frame.defId body.tbMeta
      progMeta.bodyMeta) st2.mem 0 [ty] [v] p.vtables = true)
    (hdisjoint : spansPairwiseDisjoint (tbEntryValueSpans (lookupBodyTbMeta
      f.frame.defId body.tbMeta progMeta.bodyMeta) st2.mem 0 [ty] [v]
        p.vtables) = true)
    (howned : tbReturnOwnedTreeOk p.vtables st2.mem ty v = true)
    (hre : tbReborrowVal st2 none .default_ false ty v tag (lookupLocalFacts 0
        (lookupBodyTbMeta f.frame.defId body.tbMeta
          progMeta.bodyMeta).localFacts)
      (lookupPointeeSize 0 (lookupBodyTbMeta f.frame.defId body.tbMeta
        progMeta.bodyMeta).pointeeSizes) p.vtables
      (lookupBodyTbMeta f.frame.defId body.tbMeta
        progMeta.bodyMeta).structFieldFacts = .ok (st3, tag'))
    (hdst : f.frame.retDst? = some ⟨d, []⟩)
    (htarget : f.frame.retTarget? = some target)
    (hpending : caller.pending = none)
    (hactive : activeFrameBody p caller.frame = some callerBody)
    (hblock : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.frame.blockIdx = some callerBb)
    (hdstTy : Trusted.MirSemantics.getElem? callerBody.locals d = some ty)
    (hat : Nat.beq caller.frame.stmtIdx callerBb.statements.length = true)
    (hcall : callerBb.terminator =
      .call callee args ⟨d, []⟩ (some target) unwind)
    (hslot : Trusted.MirSemantics.getElem? caller.frame.locals d =
      some (.immediate slot))
    (hv : checkValV2 v ty = true)
    (hls : Trusted.MirSemantics.setElem? caller.frame.locals d
      (.immediate (some v)) = some ls2)
    (hts : Trusted.MirSemantics.setElem? caller.localTags d tag' = some ts2) :
    evalStepTbWith p progMeta 0 s = .step { st3 with
      frames := { caller with
        frame := { caller.frame with
          blockIdx := target, stmtIdx := 0, locals := ls2 }
        localTags := ts2 } :: rest } := by
  have hstep : evalStepTbWithState p progMeta 0 s =
      evalReturnToCallerTb progMeta p body bb f caller rest s := by
    unfold evalStepTbWithState
    rw [h.frames]
    dsimp only
    rw [h.active]
    dsimp only
    rw [h.block]
    dsimp only
    rw [hend, hlen, hterm]
    rfl
  refine of_state (hstep.trans ?_)
  unfold evalReturnToCallerTb
  rw [hcleanup, hty]
  dsimp only
  rw [ite_false_of (fun h => nomatch h), hread]
  dsimp only
  rw [hexit]
  dsimp only
  rw [hvalid, hdisjoint, howned, ite_false_of (fun h => nomatch h), hre]
  dsimp only
  rw [hdst, htarget, hactive]
  dsimp only
  rw [hblock, hdstTy]
  dsimp only
  rw [hat, ite_false_of (fun h => nomatch h), hpending, hcall]
  dsimp only [writePlaceTb, resolvePlaceDestTb]
  rw [write_local hslot hv hls hts]

end

end Anneal.MiriTreeBorrows.Calls

end
