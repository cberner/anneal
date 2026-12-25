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
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Operand
public import Anneal.AutoV2.Args
public import Anneal.AutoV2.Borrow
public import Anneal.AutoV2.Scalar
public import Anneal.AutoV2.ScalarRvalue
public import Anneal.AutoV2.Aggregate
public import Anneal.AutoV2.Hazard
public import Anneal.AutoV2.Stmt
public import Anneal.AutoV2.Branch
public import Anneal.AutoV2.Transfer
public import Anneal.AutoV2.NoRef
public import Anneal.AutoV2.Spans
public import Anneal.AutoV2.Entry
public import Anneal.AutoV2.CoreScalar
public import Anneal.AutoV2.CoreRange
public import Anneal.AutoV2.Core
public import Anneal.AutoV2.Panic
public import Anneal.AutoV2.Check
public import Anneal.AutoV2.Step
public import Anneal.AutoV2.StepCall

public section

/-!
# Soundness of the checker (`Anneal.AutoV2.Sound`)

`Inv` describes a state whose active frame is accepted from its current
statement and whose callers wait for a result. Every step of such a state
either ends the execution or leads to another such state (`inv_step`).

`inv_step` is also where the checker decides which outcomes are safe: a step
may end the execution with any `TerminalOut`. It never faults.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-! ## What acceptance provides -/

theorem accept_of_certOf {E : Env} : ∀ {S S' : Certs} {d : DefId} {C : Cert},
    S'.all (fun p => acceptBody E S p.1 p.2) = true → certOf S' d = some C →
      acceptBody E S d C = true
  | _, [], _, _, _, h => by injection h
  | S, (e, C') :: S', d, C, hAll, h => by
    unfold certOf at h
    cases he : Nat.beq e d with
    | true =>
      rw [he] at h
      injection h with h
      subst h
      have hed := nat_eq_of_beq he
      subst hed
      exact bool_and_left hAll
    | false =>
      rw [he] at h
      exact accept_of_certOf (S' := S') (bool_and_right hAll) h

/-- What `acceptBody` establishes. -/
structure BodyOk (E : Env) (S : Certs) (d : DefId) (C : Cert) (body : Body)
    (rty : MirTy) : Prop where
  code : Trusted.MirSemantics.getElem? E.bodies d = some body
  sup : LocalsSupported body.locals
  ret : Trusted.MirSemantics.getElem? body.locals 0 = some rty
  noRef : isNoRefTy rty = true
  entry : covers C (entryState body) 0 = true
  blocks : acceptBlocks E S C body.locals C body.basicBlocks = true

theorem acceptBody_inv {E : Env} {S : Certs} {d : DefId} {C : Cert}
    (h : acceptBody E S d C = true) : ∃ body rty, BodyOk E S d C body rty := by
  unfold acceptBody at h
  cases hb : Trusted.MirSemantics.getElem? E.bodies d with
  | none => rw [hb] at h; injection h
  | some body =>
    rw [hb] at h
    dsimp only at h
    have h3 := bool_and_left h
    have h2 := bool_and_left h3
    cases hr : Trusted.MirSemantics.getElem? body.locals 0 with
    | none => rw [hr] at h2; injection bool_and_right h2
    | some rty =>
      rw [hr] at h2
      refine ⟨body, rty, hb, fun k ty hk => ?_, hr, bool_and_right h2,
        bool_and_right h3, bool_and_right h⟩
      exact all_mem (bool_and_left h2) _ (mem_of_getElem? hk)

/-- An accepted block. -/
theorem acceptBlocks_get {E : Env} {S : Certs} {C : Cert} {tys : List MirTy} :
    ∀ {cs : Cert} {bbs : List BasicBlock} {t : Nat} {st : List AS},
      acceptBlocks E S C tys cs bbs = true →
      Trusted.MirSemantics.getElem? cs t = some (some st) →
      ∃ bb, Trusted.MirSemantics.getElem? bbs t = some bb ∧
        bb.cleanup = false ∧
        acceptFrom E S C tys bb.terminator bb.statements st = true
  | [], _, _, _, _, h => by injection h
  | _ :: _, [], _, _, h, _ => by injection h
  | c :: cs, bb :: bbs, 0, st, h, hc => by
    injection hc with hc
    subst hc
    have h1 := bool_and_left h
    exact ⟨bb, rfl, bool_not_true_eq_false (bool_and_left h1),
      bool_and_right h1⟩
  | c :: cs, bb :: bbs, t + 1, st, h, hc =>
    acceptBlocks_get (cs := cs) (bbs := bbs) (t := t) (bool_and_right h) hc

/-! ## The invariant -/

section
variable {p : Program} {S : Certs} {W : WriteSet}

/-- The active frame, which started from the snapshot `B`, is accepted from
its current statement. -/
@[expose] def Active (p : Program) (S : Certs) (W : WriteSet) (B : MemoryState)
    (m : MemoryState) (frame : FrameState) (rty : MirTy) : Prop :=
  ∃ body C bb st, frame.sysrootOp? = none ∧
    certOf S frame.defId = some C ∧ BodyOk (envOf p) S frame.defId C body rty ∧
    Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb ∧
    bb.cleanup = false ∧
    FrameOk W B body.locals st frame.locals m ∧
    acceptFrom (envOf p) S C body.locals bb.terminator
      (bb.statements.drop frame.stmtIdx) st = true ∧
    frame.stmtIdx ≤ bb.statements.length

/-- The callers of a frame that returns an `rty` and started from the snapshot
`B`. -/
@[expose] def Callers (p : Program) (S : Certs) (W : WriteSet) :
    List FrameState → FrameState → MirTy → MemoryState → Prop
  | [], _, _, _ => True
  | c :: cs, callee, rty, B =>
    ∃ k t body C st B' rty', Waiting p c k t body rty ∧
      callee.retDst? = some ⟨k, []⟩ ∧ callee.retTarget? = some t ∧
      c.sysrootOp? = none ∧ certOf S c.defId = some C ∧
      BodyOk (envOf p) S c.defId C body rty' ∧
      isImmSlot st k = true ∧ FrameOk W B' body.locals st c.locals B ∧
      covers C (setSlot k (.val .any) st) t = true ∧
      Callers p S W cs c rty' B'

/-- A state in which every frame is accepted. -/
@[expose] def Inv (p : Program) (S : Certs) (W : WriteSet) (s : State) :
    Prop :=
  ∃ frame callers B rty, s.frames = frame :: callers ∧
    Active p S W B s.mem frame rty ∧ Callers p S W callers frame rty B

theorem activeBody {frame : FrameState} {body : Body}
    (h1 : frame.sysrootOp? = none)
    (h2 : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body) :
    activeFrameBody p frame = some body := by
  unfold activeFrameBody
  rw [h1]
  exact h2

/-- Arriving at a block that the certificate covers. -/
theorem Active.jump {B m : MemoryState} {frame : FrameState} {rty : MirTy}
    {body : Body} {C : Cert} {st : List AS} {ls : List LocalSlot}
    {t : BasicBlockId} (hSys : frame.sysrootOp? = none)
    (hC : certOf S frame.defId = some C)
    (hB : BodyOk (envOf p) S frame.defId C body rty)
    (hF : FrameOk W B body.locals st ls m) (hCov : covers C st t = true) :
    Active p S W B m
      { frame with locals := ls, blockIdx := t, stmtIdx := 0 } rty := by
  unfold covers at hCov
  cases hc : Trusted.MirSemantics.getElem? C t with
  | none => rw [hc] at hCov; injection hCov
  | some o =>
    rw [hc] at hCov
    cases o with
    | none => injection hCov
    | some st' =>
      exact match acceptBlocks_get hB.blocks hc with
      | ⟨bb, hbb, hCl, hAcc⟩ => by
        exact ⟨body, C, bb, st', hSys, hC, hB, hbb, hCl, hF.weaken hCov, hAcc,
          Nat.zero_le _⟩

/-! ## Panics -/

/-- A panic that leaves every caller ends the execution. -/
theorem propagate_done (hH : p.hasLocalPanicHandler = false)
    (hPS : p.panicStrategy = .unwind) (cm : CallerMemory) :
    ∀ {cs : List FrameState} {callee : FrameState} {rty : MirTy}
      {B m : MemoryState}, Callers p S W cs callee rty B → MemWf m →
      MemExt W B m → ∃ o, propagateUnwindV2 p m cm cs = .done o
  | [], _, _, _, m, _, _, _ => ⟨_, rfl⟩
  | c :: cs, callee, rty, B, m, h, hWf, hExt => by
    exact match h with
    | ⟨k, t, body, C, st, B', rty', hW, _, _, _, _, _, _, hF, _, hRest⟩ => by
      exact match hW.term with
      | ⟨bb, cal, args, uw, hbb, hterm, hidx, huw⟩ => by
        exact match (hF.transfer hExt hWf).free with
        | ⟨m', hD, hWf', hExt'⟩ => by
          cases uw with
          | cleanup tgt => injection huw
          | unreachable => rw [hPS] at huw; injection huw
          | terminate =>
            refine ⟨.aborted (extractCallerMemory cm m), ?_⟩
            dsimp only [propagateUnwindV2]
            rw [hW.code]
            dsimp only
            rw [hbb]
            dsimp only
            rw [hidx, nat_beq_refl, hterm]
            change (if p.hasLocalPanicHandler then
              StepResult.fault FaultKind.unsupported
              else .done (TerminalOut.aborted (extractCallerMemory cm m))) = _
            rw [hH]
            rfl
          | continue_ =>
            exact match propagate_done hH hPS cm hRest hWf' hExt' with
            | ⟨o, ho⟩ => by
              refine ⟨o, ?_⟩
              dsimp only [propagateUnwindV2]
              rw [hW.code]
              dsimp only
              rw [hbb]
              dsimp only
              rw [hidx, nat_beq_refl, hterm]
              change (match deallocateFrameLocalsV2 m c.locals with
                | .error k => StepResult.fault k
                | .ok mem2 => propagateUnwindV2 p mem2 cm cs) = _
              rw [hD]
              exact ho

/-- A panic that the checker allows is a safe outcome. -/
theorem panic_done {body : Body} {tys : List MirTy} {frame : FrameState}
    {callers : List FrameState} {rty : MirTy} {B m : MemoryState}
    {ls : List LocalSlot} {st : List AS} {uw : UnwindAction}
    (cm : CallerMemory) (hOk : panicOk (envOf p) uw = true)
    (hF : FrameOk W B tys st ls m) (hC : Callers p S W callers frame rty B) :
    ∃ o, afterPanic p body { frame with locals := ls } callers m cm uw =
      .done o := by
  have hH : p.hasLocalPanicHandler = false :=
    bool_not_true_eq_false (bool_and_left hOk)
  have hU : unwindOk p.panicStrategy uw = true := bool_and_right hOk
  have hOne : ∃ o, evalSingleFrameUnwindPanicV2 body
      { frame with locals := ls } m cm p.panicStrategy uw
        p.hasLocalPanicHandler = .done o := by
    unfold evalSingleFrameUnwindPanicV2
    rw [hH]
    cases hps : p.panicStrategy with
    | abort =>
      cases uw with
      | cleanup tgt => injection hU
      | _ => exact ⟨_, rfl⟩
    | unwind =>
      cases uw with
      | cleanup tgt => injection hU
      | unreachable => rw [hps] at hU; injection hU
      | terminate => exact ⟨_, rfl⟩
      | continue_ =>
        exact match hF.free with
        | ⟨m', hD, _⟩ => by
          change ∃ o, ((match deallocateFrameLocalsV2 m ls with
            | .error k => .fault k
            | .ok mem1 => .done (.unwound
              (extractReturnMemoryV2 cm mem1 []))) :
              StepResult State TerminalOut) = .done o
          rw [hD]
          exact ⟨_, rfl⟩
  cases callers with
  | nil => exact hOne
  | cons c cs =>
    have hAtt : ∃ o, attachCallers (c :: cs) (evalSingleFrameUnwindPanicV2 body
        { frame with locals := ls } m cm p.panicStrategy uw
          p.hasLocalPanicHandler) = .done o := by
      exact match hOne with
      | ⟨o, ho⟩ => by rw [ho]; exact ⟨o, rfl⟩
    unfold afterPanic
    dsimp only
    cases uw with
    | continue_ =>
      cases hps : p.panicStrategy with
      | abort =>
        rw [hps] at hAtt
        exact hAtt
      | unwind =>
        exact match hF.free with
        | ⟨m', hD, hWf', hExt'⟩ => by
          change ∃ o, evalUnwindPanicV2 p body { frame with locals := ls }
            (c :: cs) m cm .continue_ = .done o
          unfold evalUnwindPanicV2
          rw [hH, hps]
          change ∃ o, (match deallocateFrameLocalsV2 m ls with
            | .error k => StepResult.fault k
            | .ok mem1 => propagateUnwindV2 p mem1 cm (c :: cs)) = .done o
          rw [hD]
          exact propagate_done hH hps cm hC hWf' hExt'
    | _ => exact hAtt

/-- What one step provides. -/
@[expose] def StepOk (p : Program) (S : Certs) (W : WriteSet) (s : State) :
    Prop :=
  (∃ s', evalStepV2 p s = .step s' ∧ Inv p S W s') ∨
    ∃ o, evalStepV2 p s = .done o

end

end Anneal.AutoV2
