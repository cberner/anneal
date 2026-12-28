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
public import Anneal.AutoV2.Sound

public section

/-!
# Every step preserves the invariant (`Anneal.AutoV2.Preserve`)
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

section
variable {p : Program} {S : Certs} {W : WriteSet}

theorem Callers.congr {cs : List FrameState} {f f' : FrameState} {rty : MirTy}
    {B : MemoryState} (h1 : f'.retDst? = f.retDst?)
    (h2 : f'.retTarget? = f.retTarget?) (h : Callers p S W cs f rty B) :
    Callers p S W cs f' rty B := by
  cases cs with
  | nil => exact True.intro
  | cons c cs =>
    exact match h with
    | ⟨k, t, body, C, st, B', rty', hW, hd, ht, hRest⟩ => by
      exact ⟨k, t, body, C, st, B', rty', hW, h1.trans hd, h2.trans ht, hRest⟩

/-- The callers do not notice that the snapshot of the active frame grew. -/
theorem Callers.grown {cs : List FrameState} {f : FrameState} {rty : MirTy}
    {B B' : MemoryState} (h : Callers p S W cs f rty B)
    (hG : Grown W B B') : Callers p S W cs f rty B' := by
  cases hG with
  | inl he => rw [he]; exact h
  | inr hG =>
    cases cs with
    | nil => exact True.intro
    | cons c cs =>
      exact match h with
      | ⟨k, t, body, C, st, B2, rty', h1, h2, h3, h4, h5, h6, h7, hF, h8⟩ =>
        ⟨k, t, body, C, st, B2, rty', h1, h2, h3, h4, h5, h6, h7,
          hF.transfer hG.1 hG.2, h8⟩

/-- Facts about the active frame, collected for the lemmas below. -/
structure Here (p : Program) (S : Certs) (W : WriteSet) (B m : MemoryState)
    (frame : FrameState) (callers : List FrameState) (rty : MirTy)
    (body : Body) (C : Cert) (bb : BasicBlock) (st : List AS) : Prop where
  sys : frame.sysrootOp? = none
  cert : certOf S frame.defId = some C
  ok : BodyOk (envOf p) S frame.defId C body rty
  block : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
    some bb
  clean : bb.cleanup = false
  desc : FrameOk W B body.locals st frame.locals m
  below : Callers p S W callers frame rty B

theorem Here.code {B m : MemoryState} {frame : FrameState}
    {callers : List FrameState} {rty : MirTy} {body : Body} {C : Cert}
    {bb : BasicBlock} {st : List AS}
    (h : Here p S W B m frame callers rty body C bb st) :
    activeFrameBody p frame = some body := activeBody h.sys h.ok.code

section
variable {B m : MemoryState} {frame : FrameState} {callers : List FrameState}
  {rty : MirTy} {body : Body} {C : Cert} {bb : BasicBlock} {st : List AS}
  {cm : CallerMemory}

/-- A jump to a covered block. -/
theorem Here.jump (h : Here p S W B m frame callers rty body C bb st)
    {st' : List AS} {ls : List LocalSlot} {m' : MemoryState}
    {t : BasicBlockId} (hF : FrameOk W B body.locals st' ls m')
    (hCov : covers C st' t = true) :
    Inv p S W (jumpState frame callers ls m' cm t) :=
  ⟨_, callers, B, rty, rfl, Active.jump h.sys h.cert h.ok hF hCov,
    Callers.congr (f := frame) rfl rfl h.below⟩

theorem coversAll_mem : ∀ {es : List Edge} {t : BasicBlockId} {st : List AS},
    coversAll C es = true → (t, st) ∈ es → covers C st t = true
  | [], _, _, _, h => by cases h
  | (t', st') :: es, t, st, h, hm => by
    cases hm with
    | head => exact bool_and_left h
    | tail _ hm => exact coversAll_mem (es := es) (bool_and_right h) hm

theorem Here.edges (h : Here p S W B m frame callers rty body C bb st)
    {es : List Edge} {ls : List LocalSlot} {m' : MemoryState}
    {t : BasicBlockId} (hAll : coversAll C es = true)
    (hE : EdgeOk W B body.locals ls m' es t) :
    Inv p S W (jumpState frame callers ls m' cm t) :=
  match hE with
  | ⟨_, hm, hF⟩ => h.jump hF (coversAll_mem hAll hm)

/-- One statement. -/
theorem Here.stmt (h : Here p S W B m frame callers rty body C bb st)
    {stmt : StatementKind}
    (hs : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some stmt)
    (hAcc : acceptFrom (envOf p) S C body.locals bb.terminator
      (bb.statements.drop frame.stmtIdx) st = true) :
    StepOk p S W ⟨frame :: callers, cm, m⟩ := by
  rw [drop_of_getElem? hs] at hAcc
  unfold acceptFrom at hAcc
  cases h1 : absStmt body.locals st stmt with
  | none => rw [h1] at hAcc; injection hAcc
  | some st' =>
    rw [h1] at hAcc
    exact match absStmt_ok cm h.ok.sup h.desc h1 with
    | ⟨B', ls', m', hG, hE, hF⟩ => by
      refine .inl ⟨_, step_stmt h.code h.block hs hE, ?_⟩
      exact ⟨_, callers, B', rty, rfl,
        ⟨body, C, bb, st', h.sys, h.cert, h.ok, h.block, h.clean, hF, hAcc,
          Nat.succ_le_of_lt (lt_of_getElem? hs)⟩,
          Callers.congr (f := frame) rfl rfl (h.below.grown hG)⟩

/-- `goto`. -/
theorem Here.goto (h : Here p S W B m frame callers rty body C bb st)
    (hA : AtTerm p frame body bb) {t : BasicBlockId}
    (ht : bb.terminator = .goto t) (hCov : covers C st t = true) :
    StepOk p S W ⟨frame :: callers, cm, m⟩ :=
  .inl ⟨_, step_goto hA ht, h.jump h.desc hCov⟩

/-- `switchInt`. -/
theorem Here.switch (h : Here p S W B m frame callers rty body C bb st)
    (hA : AtTerm p frame body bb) {discr : Operand} {targets : SwitchTargets}
    (ht : bb.terminator = .switchInt discr targets) {ty : MirTy} {a : AV}
    {st1 : List AS} {es : List Edge}
    (h1 : absOperand body.locals st discr = some (ty, a, st1))
    (h2 : switchEdges st1 ty a targets = some es)
    (hAll : coversAll C es = true) :
    StepOk p S W ⟨frame :: callers, cm, m⟩ := by
  exact match absOperand_ok h.ok.sup h.desc h1 with
  | ⟨v, ls1, hE, hF, hAV, _⟩ => by
    unfold switchEdges at h2
    cases hb : isBoolTy ty with
    | true =>
      rw [hb] at h2
      have hT := isBoolTy_eq hb
      subst hT
      exact match bool_check_inv hAV.check with
      | ⟨b, hv⟩ => by
        subst hv
        exact match boolEdges_ok hF hAV h2 with
        | ⟨t, hT, hEdge⟩ => by
          exact .inl ⟨_, step_switch hA ht (evalPrimitive_ok hE rfl) hT,
            h.edges hAll hEdge⟩
    | false =>
      rw [hb] at h2
      cases hi : asInt ty with
      | none => rw [hi] at h2; injection h2
      | some q =>
        exact match q, hi with
        | (w, s), hi => by
          rw [hi] at h2
          have hT := asInt_eq hi
          subst hT
          exact match int_check_inv hAV.check with
          | ⟨bits, hv, hwf⟩ => by
            subst hv
            change (match caseEdges st1 a w targets.branches with
              | some es => some (es ++ otherEdges st1 a targets.branches
                  targets.otherwise)
              | none => none) = some es at h2
            cases h3 : caseEdges st1 a w targets.branches with
            | none => rw [h3] at h2; injection h2
            | some es' =>
              rw [h3] at h2
              injection h2 with h2
              subst h2
              exact match caseEdges_ok (otherwise := targets.otherwise) hF hAV
                  hwf h3 with
              | ⟨t, hT, hOr⟩ => by
                refine .inl ⟨_, step_switch hA ht (evalPrimitive_ok hE rfl) hT,
                  h.edges hAll ?_⟩
                induction hOr with
                | inl hE => exact hE.left
                | inr hO =>
                  rw [hO.1]
                  exact (otherEdges_ok hF hAV hO.2).right

/-- `assert`. -/
theorem Here.assert (h : Here p S W B m frame callers rty body C bb st)
    (hA : AtTerm p frame body bb) {cond : Operand} {expected : Bool}
    {msg : AssertKind} {t : BasicBlockId} {uw : UnwindAction}
    (ht : bb.terminator = .assert cond expected msg t uw) {ty : MirTy} {a : AV}
    {st1 : List AS}
    (h1 : absOperand body.locals st cond = some (ty, a, st1))
    (hb : isBoolTy ty = true)
    (hFail : ((refineBool st1 a (!expected)).isNone ||
      assertMayFail (envOf p) msg uw) = true)
    (hAll : coversAll C (edge t (refineBool st1 a expected)) = true) :
    StepOk p S W ⟨frame :: callers, cm, m⟩ := by
  exact match absOperand_ok h.ok.sup h.desc h1 with
  | ⟨v, ls1, hE, hF, hAV, _⟩ => by
    have hT := isBoolTy_eq hb
    subst hT
    exact match bool_check_inv hAV.check with
    | ⟨b, hv⟩ => by
      subst hv
      have hStep := step_assert (callers := callers) (cm := cm) hA ht
        (evalPrimitive_ok hE rfl)
      exact match refineBool_ok hF hAV with
      | ⟨st2, hr, hF2⟩ => by
        cases hbe : b == expected with
        | true =>
          rw [hbe] at hStep
          have hEq : b = expected := eq_of_beq hbe
          subst hEq
          exact .inl ⟨_, hStep, h.edges hAll ⟨st2, mem_edge hr, hF2⟩⟩
        | false =>
          have hNe : b = !expected := by
            cases b <;> cases expected <;> first | rfl | injection hbe
          rw [← hNe, hr] at hFail
          have hM : assertMayFail (envOf p) msg uw = true := hFail
          rw [hbe] at hStep
          have hMay : assertMsgMayPanicV2 msg p.overflowChecks = true :=
            bool_and_left hM
          rw [hMay] at hStep
          exact match panic_done (body := body) cm (bool_and_right hM) hF
              h.below with
          | ⟨o, ho⟩ => by exact .inr ⟨o, hStep.trans ho⟩

end

end

end Anneal.AutoV2
