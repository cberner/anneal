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
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.CoreScalar

public section

/-!
# One step of a frame above its callers (`Anneal.AutoV2.Step`)

The semantics has two copies of the code for terminators that can panic: one
for a single frame and one for a frame with callers under `panic=unwind`.
These equations describe both in the same form, with the panic path in
`afterPanic`.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- What the semantics does when the active frame panics. -/
@[expose] noncomputable def afterPanic (p : Program) (body : Body)
    (frame : FrameState) (callers : List FrameState) (m : MemoryState)
    (cm : CallerMemory) (uw : UnwindAction) : StepResult State TerminalOut :=
  match callers with
  | [] =>
    evalSingleFrameUnwindPanicV2 body frame m cm p.panicStrategy uw
      p.hasLocalPanicHandler
  | _ :: _ =>
    match uw, p.panicStrategy with
    | .continue_, .unwind => evalUnwindPanicV2 p body frame callers m cm uw
    | _, _ =>
      attachCallers callers (evalSingleFrameUnwindPanicV2 body frame m cm
        p.panicStrategy uw p.hasLocalPanicHandler)

/-- The state after a jump of the active frame to block `t`. -/
@[expose] def jumpState (frame : FrameState) (callers : List FrameState)
    (ls : List LocalSlot) (m : MemoryState) (cm : CallerMemory)
    (t : BasicBlockId) : State where
  frames := { frame with locals := ls, blockIdx := t, stmtIdx := 0 } :: callers
  callerMem := cm
  mem := m

/-- The active frame is about to run the terminator of `bb`. -/
structure AtTerm (p : Program) (frame : FrameState) (body : Body)
    (bb : BasicBlock) : Prop where
  code : activeFrameBody p frame = some body
  block : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
    some bb
  done : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = none
  idx : Nat.beq frame.stmtIdx bb.statements.length = true

section
variable {p : Program} {frame : FrameState} {callers : List FrameState}
  {body : Body} {bb : BasicBlock} {m m1 : MemoryState} {cm : CallerMemory}
  {ls1 : List LocalSlot}

theorem attach_jump (ls : List LocalSlot) (t : BasicBlockId) :
    attachCallers callers
      (jumpToBlock { frame with locals := ls } m cm t) =
      .step (jumpState frame callers ls m cm t) := by
  cases callers <;> rfl

/-- One statement. -/
theorem step_stmt {stmt : StatementKind} {s' : State}
    (hb : activeFrameBody p frame = some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hs : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some stmt)
    (he : evalStatementV2 body frame m cm stmt = .step s') :
    evalStepV2 p ⟨frame :: callers, cm, m⟩ =
      .step { s' with frames := s'.frames ++ callers } := by
  unfold evalStepV2
  dsimp only
  rw [hb]
  dsimp only
  rw [hbb]
  dsimp only
  rw [hs]
  dsimp only
  rw [he]
  cases callers with
  | nil =>
    change StepResult.step s' = .step { s' with frames := s'.frames ++ [] }
    have hNil : ∀ xs : List FrameState, xs ++ [] = xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih => exact congrArg (List.cons x) ih
    rw [hNil]
  | cons c cs => rfl

/-- `goto`. -/
theorem step_goto {t : BasicBlockId} (h : AtTerm p frame body bb)
    (ht : bb.terminator = .goto t) :
    evalStepV2 p ⟨frame :: callers, cm, m⟩ =
      .step (jumpState frame callers frame.locals m cm t) := by
  unfold evalStepV2
  dsimp only
  rw [h.code]
  dsimp only
  rw [h.block]
  dsimp only
  rw [h.done, h.idx, ht]
  change attachCallers callers (evalTerminatorV2 body bb frame m cm _ _ _) = _
  unfold evalTerminatorV2
  rw [ht]
  exact attach_jump frame.locals t

/-- `switchInt`. -/
theorem step_switch {discr : Operand} {targets : SwitchTargets} {v : Val}
    {t : BasicBlockId} (h : AtTerm p frame body bb)
    (ht : bb.terminator = .switchInt discr targets)
    (hv : evalPrimitiveOperandV2 body.locals frame.locals m discr =
      .ok (v, ls1, m1))
    (hTarget : (match v with
      | .scalar sv =>
        evalSwitchBranches sv.width sv.bits targets.otherwise targets.branches
      | .bool b => evalBoolSwitchBranches b targets.otherwise targets.branches
      | _ => .error .unsupported) = .ok t) :
    evalStepV2 p ⟨frame :: callers, cm, m⟩ =
      .step (jumpState frame callers ls1 m1 cm t) := by
  unfold evalStepV2
  dsimp only
  rw [h.code]
  dsimp only
  rw [h.block]
  dsimp only
  rw [h.done, h.idx, ht]
  change attachCallers callers (evalTerminatorV2 body bb frame m cm _ _ _) = _
  unfold evalTerminatorV2
  rw [ht]
  dsimp only
  rw [hv]
  cases v with
  | scalar sv =>
    dsimp only at hTarget
    dsimp only
    rw [hTarget]
    exact attach_jump ls1 t
  | bool b =>
    dsimp only at hTarget
    dsimp only
    rw [hTarget]
    exact attach_jump ls1 t
  | _ => injection hTarget

/-- Result of a terminator that jumps, panics, or faults. -/
inductive TermOut where
  | jump (ls : List LocalSlot) (m : MemoryState) (t : BasicBlockId)
  | trap (ls : List LocalSlot) (m : MemoryState) (uw : UnwindAction)
  | fault (k : FaultKind)

/-- `TermOut` for a frame without callers. -/
@[expose] noncomputable def TermOut.single (p : Program) (body : Body)
    (frame : FrameState) (cm : CallerMemory) :
    TermOut → StepResult State TerminalOut
  | .jump ls m t => jumpToBlock { frame with locals := ls } m cm t
  | .trap ls m uw =>
    evalSingleFrameUnwindPanicV2 body { frame with locals := ls } m cm
      p.panicStrategy uw p.hasLocalPanicHandler
  | .fault k => .fault k

/-- `TermOut` for a frame with callers that unwinds. -/
@[expose] noncomputable def TermOut.multi (p : Program) (body : Body)
    (frame : FrameState) (callers : List FrameState) (cm : CallerMemory) :
    TermOut → StepResult State TerminalOut
  | .jump ls m t =>
    attachCallers callers (jumpToBlock { frame with locals := ls } m cm t)
  | .trap ls m uw =>
    evalUnwindPanicV2 p body { frame with locals := ls } callers m cm uw
  | .fault k => .fault k

/-- `TermOut` for any frame. -/
@[expose] noncomputable def TermOut.step (p : Program) (body : Body)
    (frame : FrameState) (callers : List FrameState) (cm : CallerMemory) :
    TermOut → StepResult State TerminalOut
  | .jump ls m t => .step (jumpState frame callers ls m cm t)
  | .trap ls m uw =>
    afterPanic p body { frame with locals := ls } callers m cm uw
  | .fault k => .fault k

/-- The unwind action of a terminator that may panic. -/
@[expose] def panicEdge : TerminatorKind → Option UnwindAction
  | .assert _ _ _ _ uw => some uw
  | .coreCall _ _ _ _ uw => some uw
  | _ => none

theorem TermOut.attach (c : FrameState) (cs : List FrameState)
    {uw : UnwindAction}
    {o : TermOut} (huw : ∀ ls m u, o = .trap ls m u → u = uw)
    (hn : uw ≠ .continue_ ∨ p.panicStrategy ≠ .unwind) :
    attachCallers (c :: cs) (o.single p body frame cm) =
      o.step p body frame (c :: cs) cm := by
  cases o with
  | jump ls m t => rfl
  | fault k => rfl
  | trap ls m u =>
    have hu := huw ls m u rfl
    subst hu
    unfold TermOut.single TermOut.step afterPanic
    dsimp only
    cases u with
    | continue_ =>
      cases hps : p.panicStrategy with
      | unwind =>
        induction hn with
        | inl hn => exact absurd rfl hn
        | inr hn => exact absurd hps hn
      | abort => rfl
    | _ => rfl

/-- A terminator that may panic. Both copies of the semantics compute `o`. -/
theorem step_out {uw : UnwindAction} {o : TermOut} (h : AtTerm p frame body bb)
    (ht : panicEdge bb.terminator = some uw)
    (hOne : evalTerminatorV2 body bb frame m cm p.panicStrategy
      p.hasLocalPanicHandler p.overflowChecks = o.single p body frame cm)
    (hMulti : p.panicStrategy = .unwind →
      evalUnwindableTermWithCallersV2 p body bb frame callers m cm =
        o.multi p body frame callers cm)
    (huw : ∀ ls m u, o = .trap ls m u → u = uw) :
    evalStepV2 p ⟨frame :: callers, cm, m⟩ =
      o.step p body frame callers cm := by
  unfold evalStepV2
  dsimp only
  rw [h.code]
  dsimp only
  rw [h.block]
  dsimp only
  rw [h.done, h.idx]
  have hMultiStep : ∀ (c : FrameState) (cs : List FrameState),
      callers = c :: cs → p.panicStrategy = .unwind → uw = .continue_ →
      o.multi p body frame callers cm = o.step p body frame callers cm := by
    intro c cs hc hps hu
    subst hc
    cases o with
    | jump ls m t => rfl
    | fault k => rfl
    | trap ls m u =>
      have hu' := huw ls m u rfl
      subst hu'
      subst hu
      unfold TermOut.multi TermOut.step afterPanic
      dsimp only
      rw [hps]
  have hAttach := fun c cs => TermOut.attach (p := p) (body := body)
    (frame := frame) (cm := cm) c cs huw
  cases hterm : bb.terminator with
  | assert cnd e msg t u =>
    rw [hterm] at ht
    injection ht with ht
    subst ht
    cases callers with
    | nil => exact hOne
    | cons c cs =>
      cases u with
      | continue_ =>
        cases hps : p.panicStrategy with
        | unwind => exact (hMulti hps).trans (hMultiStep c cs rfl hps rfl)
        | abort =>
          rw [hps] at hOne
          exact (congrArg (attachCallers (c :: cs)) hOne).trans
            (hAttach c cs (.inr (by rw [hps]; intro hc; injection hc)))
      | _ =>
        exact (congrArg (attachCallers (c :: cs)) hOne).trans
          (hAttach c cs (.inl (by intro hc; injection hc)))
  | coreCall op args dst t u =>
    rw [hterm] at ht
    injection ht with ht
    subst ht
    cases callers with
    | nil => exact hOne
    | cons c cs =>
      cases u with
      | continue_ =>
        cases hps : p.panicStrategy with
        | unwind => exact (hMulti hps).trans (hMultiStep c cs rfl hps rfl)
        | abort =>
          rw [hps] at hOne
          exact (congrArg (attachCallers (c :: cs)) hOne).trans
            (hAttach c cs (.inr (by rw [hps]; intro hc; injection hc)))
      | _ =>
        exact (congrArg (attachCallers (c :: cs)) hOne).trans
          (hAttach c cs (.inl (by intro hc; injection hc)))
  | _ => rw [hterm] at ht; injection ht

/-- An assertion that evaluates to `b`. -/
theorem step_assert {cond : Operand} {expected b : Bool} {msg : AssertKind}
    {t : BasicBlockId} {uw : UnwindAction} (h : AtTerm p frame body bb)
    (ht : bb.terminator = .assert cond expected msg t uw)
    (hv : evalPrimitiveOperandV2 body.locals frame.locals m cond =
      .ok (.bool b, ls1, m1)) :
    evalStepV2 p ⟨frame :: callers, cm, m⟩ =
      (if b == expected then TermOut.jump ls1 m1 t
        else if assertMsgMayPanicV2 msg p.overflowChecks then .trap ls1 m1 uw
        else .fault .unsupported).step p body frame callers cm := by
  refine step_out h (by rw [ht]; rfl) ?_ (fun hps => ?_) ?_
  · unfold evalTerminatorV2
    rw [ht]
    dsimp only
    rw [hv]
    dsimp only
    cases b == expected with
    | true => rfl
    | false => cases assertMsgMayPanicV2 msg p.overflowChecks <;> rfl
  · unfold evalUnwindableTermWithCallersV2
    rw [hps, ht]
    dsimp only
    rw [hv]
    dsimp only
    cases b == expected with
    | true => rfl
    | false => cases assertMsgMayPanicV2 msg p.overflowChecks <;> rfl
  · intro ls m' u hu
    cases hb : b == expected with
    | true => rw [hb] at hu; injection hu
    | false =>
      rw [hb] at hu
      cases hm : assertMsgMayPanicV2 msg p.overflowChecks with
      | true => rw [hm] at hu; injection hu with _ _ hu; exact hu.symm
      | false => rw [hm] at hu; injection hu

/-- What a core call does after its operands were evaluated. -/
@[expose] noncomputable def coreOut (body : Body) (ls1 : List LocalSlot)
    (m1 : MemoryState) (dst : Place) (dstTy : MirTy) (t : BasicBlockId)
    (uw : UnwindAction) : CoreCallOutcome → TermOut
  | .fault k => .fault k
  | .panicked => .trap ls1 m1 uw
  | .ok v m2 =>
    match writePlaceV2 body.locals ls1 m2 dst dstTy v with
    | .error k => .fault k
    | .ok (ls2, m3) => .jump ls2 m3 t

/-- A core call whose operands evaluate to `args`. -/
theorem step_core {op : CoreCallOp} {ops : List Operand}
    {args : List (MirTy × Val)} {dst : Place} {dstTy : MirTy}
    {t : BasicBlockId} {uw : UnwindAction} {sl : LocalSlot}
    (h : AtTerm p frame body bb)
    (ht : bb.terminator = .coreCall op ops dst (some t) uw)
    (hProj : dst.projection = [])
    (hAdm : coreCallOperandsAdmittedV2 frame.locals op ops dst = true)
    (hTy : Trusted.MirSemantics.getElem? body.locals dst.localId = some dstTy)
    (hArgs : evalArgOperandsV2 body.locals frame.locals m ops =
      .ok (args, ls1, m1))
    (hSlot : Trusted.MirSemantics.getElem? ls1 dst.localId = some sl)
    (hLive : sl ≠ .dead) :
    evalStepV2 p ⟨frame :: callers, cm, m⟩ =
      (coreOut body ls1 m1 dst dstTy t uw
        (coreExec body m1 op args dstTy)).step p body frame callers cm := by
  have hP : (!dst.projection.isEmpty) = false := by rw [hProj]; rfl
  refine step_out h (by rw [ht]; rfl) ?_ (fun hps => ?_) ?_
  · unfold evalTerminatorV2
    rw [ht]
    dsimp only
    rw [hP, hAdm, hTy]
    dsimp only
    rw [hArgs]
    dsimp only
    rw [hSlot]
    have hMain : (match coreExec body m1 op args dstTy with
        | .fault k => StepResult.fault k
        | .panicked => evalSingleFrameUnwindPanicV2 body
            { frame with locals := ls1 } m1 cm p.panicStrategy uw
              p.hasLocalPanicHandler
        | .ok resVal mem2 =>
          match writePlaceV2 body.locals ls1 mem2 dst dstTy resVal with
          | .error k => .fault k
          | .ok (locals2, mem3) =>
            jumpToBlock { frame with locals := locals2 } mem3 cm t) =
        TermOut.single p body frame cm (coreOut body ls1 m1 dst dstTy t uw
          (coreExec body m1 op args dstTy)) := by
      cases coreExec body m1 op args dstTy with
      | fault k => rfl
      | panicked => rfl
      | ok v m2 =>
        unfold coreOut
        dsimp only
        cases writePlaceV2 body.locals ls1 m2 dst dstTy v <;> rfl
    cases sl with
    | dead => exact absurd rfl hLive
    | _ => exact hMain
  · unfold evalUnwindableTermWithCallersV2
    rw [hps, ht]
    dsimp only
    rw [hP, hAdm, hTy]
    dsimp only
    rw [hArgs]
    dsimp only
    rw [hSlot]
    have hMain : (match coreExec body m1 op args dstTy with
        | .fault k => StepResult.fault k
        | .panicked => evalUnwindPanicV2 p body
            { frame with locals := ls1 } callers m1 cm uw
        | .ok resVal mem2 =>
          match writePlaceV2 body.locals ls1 mem2 dst dstTy resVal with
          | .error k => .fault k
          | .ok (locals2, mem3) =>
            attachCallers callers
              (jumpToBlock { frame with locals := locals2 } mem3 cm t)) =
        TermOut.multi p body frame callers cm (coreOut body ls1 m1 dst dstTy t
          uw (coreExec body m1 op args dstTy)) := by
      cases coreExec body m1 op args dstTy with
      | fault k => rfl
      | panicked => rfl
      | ok v m2 =>
        unfold coreOut
        dsimp only
        cases writePlaceV2 body.locals ls1 m2 dst dstTy v <;> rfl
    cases sl with
    | dead => exact absurd rfl hLive
    | _ => exact hMain
  · intro ls m' u hu
    cases hx : coreExec body m1 op args dstTy with
    | ok v m2 =>
      rw [hx] at hu
      unfold coreOut at hu
      dsimp only at hu
      cases hw : writePlaceV2 body.locals ls1 m2 dst dstTy v with
      | error k => rw [hw] at hu; injection hu
      | ok q =>
        exact match q, hw with
        | (ls2, m3), hw => by rw [hw] at hu; injection hu
    | panicked =>
      rw [hx] at hu
      injection hu with _ _ hu
      exact hu.symm
    | fault k => rw [hx] at hu; injection hu

end

end Anneal.AutoV2
