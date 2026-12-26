-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.MirWp.Reflection
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.NoRef
public import Anneal.AutoV2.Entry
public import Anneal.AutoV2.Panic
public import Anneal.AutoV2.CoreScalar
public import Anneal.AutoV2.Step

public section

/-!
# Calls, returns, and panics as steps (`Anneal.AutoV2.StepCall`)
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

section
variable {p : Program} {frame : FrameState} {callers : List FrameState}
  {body : Body} {bb : BasicBlock} {m m1 : MemoryState} {cm : CallerMemory}
  {ls1 : List LocalSlot}

/-- The slot is live. -/
@[expose] def SlotLive : LocalSlot → Prop
  | .immediate _ | .indirect _ => True
  | _ => False

/-- A call into the panic runtime. -/
theorem step_panicCall {ops : List Operand} {args : List (MirTy × Val)}
    {dst : Place} {uw : UnwindAction} {sl : LocalSlot}
    (h : AtTerm p frame body bb)
    (ht : bb.terminator = .coreCall .panicAbort ops dst none uw)
    (hProj : dst.projection = [])
    (hTy : Trusted.MirSemantics.getElem? body.locals dst.localId = some .never)
    (hSlot : Trusted.MirSemantics.getElem? frame.locals dst.localId = some sl)
    (hLive : SlotLive sl)
    (hArgs : evalArgOperandsV2 body.locals frame.locals m ops =
      .ok (args, ls1, m1))
    (hValid : validatePanicAbortArgs m1 args = .ok ()) :
    evalStepV2 p ⟨frame :: callers, cm, m⟩ =
      (TermOut.trap ls1 m1 uw).step p body frame callers cm := by
  have hP : (!dst.projection.isEmpty) = false := by rw [hProj]; rfl
  refine step_out h (by rw [ht]; rfl) ?_ (fun hps => ?_) (fun ls m' u hu => by
    injection hu with _ _ hu; exact hu.symm)
  · unfold evalTerminatorV2
    rw [ht]
    dsimp only
    rw [hP, hTy, hSlot]
    cases sl with
    | immediate o => dsimp only; rw [hArgs]; dsimp only; rw [hValid]; rfl
    | indirect o => dsimp only; rw [hArgs]; dsimp only; rw [hValid]; rfl
    | _ => cases hLive
  · unfold evalUnwindableTermWithCallersV2
    rw [hps, ht]
    dsimp only
    rw [hP, hTy, hSlot]
    cases sl with
    | immediate o => dsimp only; rw [hArgs]; dsimp only; rw [hValid]; rfl
    | indirect o => dsimp only; rw [hArgs]; dsimp only; rw [hValid]; rfl
    | _ => cases hLive

/-- The value in the return slot. -/
@[expose] def ReturnsVal (m : MemoryState) (ty : MirTy) (v : Val) :
    LocalSlot → Prop
  | .immediate (some u) => u = v
  | .indirect mp => loadIndirectV2 m ty mp = .ok (some v)
  | _ => False

/-- A return from the entry body ends the execution. -/
theorem step_return_top {retTy : MirTy} {sl : LocalSlot} {v : Val}
    (h : AtTerm p frame body bb) (ht : bb.terminator = .return_)
    (hC : bb.cleanup = false)
    (hTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hSlot : Trusted.MirSemantics.getElem? frame.locals 0 = some sl)
    (hv : ReturnsVal m retTy v sl) (hF : NoRefFacts m retTy v) :
    ∃ o, evalStepV2 p ⟨[frame], cm, m⟩ = .done o := by
  have hE := hF.escape cm
  refine ⟨.returned ⟨v, extractReturnMemoryV2 cm m frame.locals⟩, ?_⟩
  unfold evalStepV2
  dsimp only
  rw [h.code]
  dsimp only
  rw [h.block]
  dsimp only
  rw [h.done, h.idx, ht]
  change evalTerminatorV2 body bb frame m cm _ _ _ = _
  unfold evalTerminatorV2
  rw [ht]
  dsimp only
  rw [hC, hTy]
  dsimp only
  rw [hSlot]
  have hFin : ∀ {k : FaultKind}, (if hasEscapingRodataPtr cm m retTy v then
        (StepResult.fault FaultKind.unsupported :
          StepResult State TerminalOut)
      else if !refsStayInCallerMem cm retTy v ||
          !(if !tyHasDynV2 retTy then refsValidInMem m retTy v
            else refsValidInMemWithVTables body.vtables m retTy v) ||
          !spansPairwiseDisjoint
            (if !tyHasDynV2 retTy then valueAccessSpans m retTy v
              else valueAccessSpansWithVTables body.vtables m retTy v) then
        .fault k
      else .done (TerminalOut.returned
        ⟨v, extractReturnMemoryV2 cm m frame.locals⟩)) =
      .done (.returned ⟨v, extractReturnMemoryV2 cm m frame.locals⟩) := by
    intro k
    rw [hE.1, hE.2.1, hF.dyn]
    change (if !true || !(refsValidInMem m retTy v) ||
      !spansPairwiseDisjoint (valueAccessSpans m retTy v) then _ else _) = _
    rw [hF.valid, hE.2.2]
    rfl
  cases sl with
  | immediate o =>
    cases o with
    | none => cases hv
    | some u =>
      have hu : u = v := hv
      subst hu
      exact hFin
  | indirect mp =>
    dsimp only
    rw [show loadIndirectV2 m retTy mp = .ok (some v) from hv]
    exact hFin
  | _ => cases hv

/-- A caller waits for the result of a call in local `k`, and continues at
block `t`. -/
structure Waiting (p : Program) (c : FrameState) (k : LocalId)
    (t : BasicBlockId) (body : Body) (dstTy : MirTy) : Prop where
  code : activeFrameBody p c = some body
  term : ∃ bb callee args uw,
    Trusted.MirSemantics.getElem? body.basicBlocks c.blockIdx = some bb ∧
      bb.terminator = .call callee args ⟨k, []⟩ (some t) uw ∧
      c.stmtIdx = bb.statements.length ∧
      unwindOk p.panicStrategy uw = true
  dst : Trusted.MirSemantics.getElem? body.locals k = some dstTy

/-- The caller continues after it received a value. -/
@[expose] def resumed (c : FrameState) (ls : List LocalSlot)
    (t : BasicBlockId) : FrameState :=
  { c with blockIdx := t, stmtIdx := 0, locals := ls }

/-- A return to a waiting caller. -/
theorem step_return_caller {retTy : MirTy} {sl : LocalSlot} {v : Val}
    {c : FrameState} {cs : List FrameState} {k : LocalId} {t : BasicBlockId}
    {cbody : Body} {ls2 : List LocalSlot} {m2 : MemoryState}
    (h : AtTerm p frame body bb) (ht : bb.terminator = .return_)
    (hC : bb.cleanup = false)
    (hTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hSlot : Trusted.MirSemantics.getElem? frame.locals 0 = some sl)
    (hv : ReturnsVal m retTy v sl)
    (hD : deallocateFrameLocalsV2 m frame.locals = .ok m1)
    (hF : NoRefFacts m1 retTy v) (hDst : frame.retDst? = some ⟨k, []⟩)
    (hTgt : frame.retTarget? = some t) (hW : Waiting p c k t cbody retTy)
    (hWrite : writePlaceDestV2 c.locals m1 (.local k) retTy v =
      .ok (ls2, m2)) :
    evalStepV2 p ⟨frame :: c :: cs, cm, m⟩ =
      .step ⟨resumed c ls2 t :: cs, cm, m2⟩ := by
  have hE := hF.escape cm
  have hDyn := hF.dyn
  have hWr : writePlaceV2 cbody.locals c.locals m1 ⟨k, []⟩ retTy v =
      .ok (ls2, m2) := hWrite
  exact match hW.term with
  | ⟨cbb, callee, args, uw, hcbb, hterm, hidx, _⟩ => by
    unfold evalStepV2
    dsimp only
    rw [h.code]
    dsimp only
    rw [h.block]
    dsimp only
    rw [h.done, h.idx, ht]
    change evalReturnToCallerV2 p body bb frame c cs m cm = _
    unfold evalReturnToCallerV2
    rw [hC, hTy]
    dsimp only
    rw [hSlot]
    cases sl with
    | immediate o =>
      cases o with
      | none => cases hv
      | some u =>
        have hu : v = u := (show u = v from hv).symm
        subst hu
        dsimp only
        rw [hD]
        dsimp only
        rw [hDyn]
        change (if !(refsValidInMem m1 retTy v) ||
          !spansPairwiseDisjoint (valueAccessSpans m1 retTy v)
        then _ else _) = _
        rw [hF.valid, hE.2.2, hDst, hTgt]
        dsimp only
        rw [hW.code]
        dsimp only
        rw [hcbb]
        dsimp only
        rw [hterm]
        dsimp only
        rw [hW.dst]
        dsimp only
        rw [hidx, nat_beq_refl, hWr]
        rfl
    | indirect mp =>
      dsimp only
      rw [show loadIndirectV2 m retTy mp = .ok (some v) from hv]
      dsimp only
      rw [hD]
      dsimp only
      rw [hDyn]
      change (if !(refsValidInMem m1 retTy v) ||
        !spansPairwiseDisjoint (valueAccessSpans m1 retTy v) then _ else _) = _
      rw [hF.valid, hE.2.2, hDst, hTgt]
      dsimp only
      rw [hW.code]
      dsimp only
      rw [hcbb]
      dsimp only
      rw [hterm]
      dsimp only
      rw [hW.dst]
      dsimp only
      rw [hidx, nat_beq_refl, hWr]
      rfl
    | _ => cases hv

/-- The frame of a callee on entry. -/
@[expose] noncomputable def calleeFrame (callee : DefId) (cb : Body)
    (args : List Val) (dst : Place) (t : BasicBlockId) : FrameState where
  defId := callee
  blockIdx := 0
  stmtIdx := 0
  locals := initLocalsLoop cb args 0 cb.locals
  retDst? := some dst
  retTarget? := some t

/-- What a call needs besides the evaluation of its operands. -/
structure CallReady (p : Program) (body : Body) (frame : FrameState)
    (ops : List Operand) (dst : Place) (uw : UnwindAction) (callee : DefId)
    (cb : Body) (dstTy : MirTy) : Prop where
  unwind : callUnwindAllowedV2 p.panicStrategy uw = true
  disjoint : moveDefinitelyDisjoint ops dst = true
  inPlace : callInPlaceArgsV2 frame.locals ops = false
  slot : localIsIndirectV2 frame.locals dst.localId = false
  dst : Trusted.MirSemantics.getElem? body.locals dst.localId = some dstTy
  code : Trusted.MirSemantics.getElem? p.bodies callee = some cb
  admitted : bodyCallAdmittedWithProgramV2 p cb = true
  ret : Trusted.MirSemantics.getElem? cb.locals 0 = some dstTy

/-- What the arguments of a call must satisfy. -/
structure ArgsReady (m : MemoryState) (cb : Body)
    (args : List (MirTy × Val)) : Prop where
  dyn : tyListHasDynV2 (paramTys cb) = false
  typed : typedArgsMatchV2 args (paramTys cb) = true
  check : checkArgsMatchV2 (argValues args) (paramTys cb) = true
  valid : refsValidInMemList m (paramTys cb) (argValues args) = true
  spans : spansPairwiseDisjoint
    (valueAccessSpansList m (paramTys cb) (argValues args)) = true

/-- A call to another body. -/
theorem step_call {callee : DefId} {ops : List Operand}
    {args : List (MirTy × Val)} {dst : Place} {t : BasicBlockId}
    {uw : UnwindAction} {cb : Body} {dstTy : MirTy} {sl : LocalSlot}
    (h : AtTerm p frame body bb)
    (ht : bb.terminator = .call callee ops dst (some t) uw)
    (hR : CallReady p body frame ops dst uw callee cb dstTy)
    (hArgs : evalArgOperandsV2 body.locals frame.locals m ops =
      .ok (args, ls1, m1))
    (hSlot : Trusted.MirSemantics.getElem? ls1 dst.localId = some sl)
    (hLive : sl ≠ .dead) (hA : ArgsReady m1 cb args) :
    evalStepV2 p ⟨frame :: callers, cm, m⟩ =
      .step ⟨calleeFrame callee cb (argValues args) dst t ::
        { frame with locals := ls1 } :: callers, cm, m1⟩ := by
  unfold evalStepV2
  dsimp only
  rw [h.code]
  dsimp only
  rw [h.block]
  dsimp only
  rw [h.done, h.idx, ht]
  change evalCallV2 p body frame callers m cm callee ops dst (some t) uw = _
  unfold evalCallV2 evalCallWithV2
  dsimp only
  rw [hR.unwind]
  dsimp only
  rw [hR.disjoint, hR.inPlace, hR.slot, hR.dst, hR.code]
  dsimp only
  rw [hR.admitted, hR.ret]
  dsimp only
  rw [Anneal.MirWp.mirTy_beq_refl, hArgs]
  dsimp only
  rw [hSlot]
  have hFin : ∀ {k : FaultKind}, (if !typedArgsMatchV2 args (paramTys cb) ||
        !checkArgsMatchV2 (argValues args) (paramTys cb) then
      (StepResult.fault FaultKind.unsupported : StepResult State TerminalOut)
      else if !(if !tyListHasDynV2 (paramTys cb) then
            refsValidInMemList m1 (paramTys cb) (argValues args)
          else refsValidInMemListWithVTables p.vtables m1 (paramTys cb)
            (argValues args)) ||
          !spansPairwiseDisjoint
            (if !tyListHasDynV2 (paramTys cb) then
              valueAccessSpansList m1 (paramTys cb) (argValues args)
            else valueAccessSpansListWithVTables p.vtables m1 (paramTys cb)
              (argValues args)) then .fault k
      else .step ⟨calleeFrame callee cb (argValues args) dst t ::
        { frame with locals := ls1 } :: callers, cm, m1⟩) =
      .step ⟨calleeFrame callee cb (argValues args) dst t ::
        { frame with locals := ls1 } :: callers, cm, m1⟩ := by
    intro k
    rw [hA.typed, hA.check, hA.dyn]
    change (if !(refsValidInMemList m1 (paramTys cb) (argValues args)) ||
      !spansPairwiseDisjoint (valueAccessSpansList m1 (paramTys cb)
        (argValues args)) then _ else _) = _
    rw [hA.valid, hA.spans]
    rfl
  cases sl with
  | dead => exact absurd rfl hLive
  | _ => exact hFin

end

end Anneal.AutoV2
