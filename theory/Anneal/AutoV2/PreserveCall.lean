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
public import Anneal.AutoV2.MutSpans
public import Anneal.AutoV2.CallArgs
public import Anneal.AutoV2.Entry
public import Anneal.AutoV2.CoreScalar
public import Anneal.AutoV2.CoreRange
public import Anneal.AutoV2.Core
public import Anneal.AutoV2.Panic
public import Anneal.AutoV2.Check
public import Anneal.AutoV2.Step
public import Anneal.AutoV2.StepCall
public import Anneal.AutoV2.Sound
public import Anneal.AutoV2.Preserve

public section

/-!
# Calls and returns preserve the invariant (`Anneal.AutoV2.PreserveCall`)
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

section
variable {p : Program} {S : Certs} {W : WriteSet} {B m : MemoryState}
  {frame : FrameState} {callers : List FrameState}
  {rty : MirTy} {body : Body} {C : Cert} {bb : BasicBlock} {st : List AS}
  {cm : CallerMemory}

theorem isLiveSlot_ok {tys : List MirTy} {ls : List LocalSlot} {k : LocalId}
    {ty : MirTy} (hF : FrameOk W B tys st ls m)
    (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hl : isLiveSlot st k = true) :
    ∃ sl, Trusted.MirSemantics.getElem? ls k = some sl ∧ SlotLive sl := by
  exact match hF.slots k ty hty with
  | ⟨s, sl, hs, hsl, hOk⟩ => by
    refine ⟨sl, hsl, ?_⟩
    unfold isLiveSlot at hl
    rw [hs] at hl
    induction s with
    | raw =>
      exact match hOk with
      | ⟨_, ho⟩ => by rw [ho]; exact True.intro
    | val a =>
      exact match hOk with
      | ⟨v, hv, _⟩ => by rw [hv]; exact True.intro
    | cell a =>
      exact match hOk with
      | ⟨_, aid, _, _, _, hv, _⟩ => by rw [hv]; exact True.intro
    | _ => injection hl

theorem SlotLive.ne_dead {sl : LocalSlot} (h : SlotLive sl) : sl ≠ .dead := by
  intro hc
  subst hc
  exact h

/-- A core call that returns to `t`, for which a rule applies to `st`. -/
theorem Here.coreEdge (h : Here p S W B m frame callers rty body C bb st)
    (hA : AtTerm p frame body bb) {op : CoreCallOp} {ops : List Operand}
    {dst : Place} {t : BasicBlockId} {uw : UnwindAction} {e : Edge}
    (ht : bb.terminator = .coreCall op ops dst (some t) uw)
    (h1 : tryCoreCall (envOf p) body.locals st op ops dst t uw = some e)
    (hCov : covers C e.2 e.1 = true) :
    StepOk p S W ⟨frame :: callers, cm, m⟩ := by
  exact match dst, ht, h1 with
  | ⟨k, _ :: _⟩, _, h1 => by injection h1
  | ⟨k, []⟩, ht, h1 => by
    unfold tryCoreCall at h1
    dsimp only at h1
    induction hty : Trusted.MirSemantics.getElem? body.locals k with
    | none => rw [hty] at h1; injection h1
    | some dstTy =>
      rw [hty] at h1
      induction hargs : absArgs body.locals st ops with
      | none => rw [hargs] at h1; injection h1
      | some r =>
        exact match r, hargs with
        | (as, st1), hargs => by
          rw [hargs] at h1
          dsimp only at h1
          induction hc : absCore st1 op as dstTy with
          | none => rw [hc] at h1; injection h1
          | some q =>
            rw [hc] at h1
            dsimp only at h1
            induction hg : (coreAdmitted st op ops ⟨k, []⟩ && isLiveSlot st1 k &&
                (!q.panics || panicOk (envOf p) uw)) with
            | false => rw [hg] at h1; injection h1
            | true =>
              rw [hg] at h1
              have g1 := bool_and_left hg
              induction hs : absStore q.st k dstTy q.ret with
              | none => rw [hs] at h1; injection h1
              | some st2 =>
                rw [hs] at h1
                injection h1 with h1
                subst h1
                exact match absArgs_ok h.ok.sup h.desc hargs with
                | ⟨vs, ls1, hE, hF, hArgs, _⟩ => by
                  exact match isLiveSlot_ok hF hty (bool_and_right g1) with
                  | ⟨sl, hsl, hLive⟩ => by
                    have hAdm := coreAdmitted_ok (dst := ⟨k, []⟩) h.desc hty hc
                      (bool_and_left g1)
                    have hStep := step_core (callers := callers) (cm := cm) hA
                      ht rfl hAdm hty hE hsl hLive.ne_dead
                    induction absCore_ok (body := body) hF hc hArgs with
                    | inl hP =>
                      rw [hP.2] at hStep
                      have hOk : panicOk (envOf p) uw = true := by
                        have := bool_and_right hg
                        rw [hP.1] at this
                        exact this
                      exact match panic_done (body := body) cm hOk hF
                            h.below with
                      | ⟨o, ho⟩ => by exact .inr ⟨o, hStep.trans ho⟩
                    | inr hR =>
                      exact match hR with
                      | ⟨v, m2, hX, hF2, hAV⟩ => by
                        exact match absStore_ok hF2 hty hAV hs with
                        | ⟨ls3, m3, hW, hF3⟩ => by
                          rw [hX] at hStep
                          have hO : coreOut body ls1 m ⟨k, []⟩ dstTy t uw
                              (.ok v m2) = .jump ls3 m3 t := by
                            unfold coreOut
                            have hWr : writePlaceV2 body.locals ls1 m2 ⟨k, []⟩
                                dstTy v = .ok (ls3, m3) := hW
                            dsimp only
                            rw [hWr]
                          rw [hO] at hStep
                          exact .inl ⟨_, hStep, h.jump hF3 hCov⟩

theorem isNeverTy_eq {ty : MirTy} (h : isNeverTy ty = true) : ty = .never := by
  cases ty with
  | never => rfl
  | _ => injection h

/-- A core call that returns to `t`. -/
theorem Here.coreCall (h : Here p S W B m frame callers rty body C bb st)
    (hA : AtTerm p frame body bb) {op : CoreCallOp} {ops : List Operand}
    {dst : Place} {t : BasicBlockId} {uw : UnwindAction} {e : Edge}
    (ht : bb.terminator = .coreCall op ops dst (some t) uw)
    (h1 : absCoreCall (envOf p) body.locals st op ops dst t uw = some e)
    (hCov : covers C e.2 e.1 = true) :
    StepOk p S W ⟨frame :: callers, cm, m⟩ := by
  unfold absCoreCall at h1
  induction h2 : tryCoreCall (envOf p) body.locals st op ops dst t uw with
  | some e' =>
    rw [h2] at h1
    injection h1 with h1
    subst h1
    exact h.coreEdge hA ht h2 hCov
  | none =>
    rw [h2] at h1
    exact Here.coreEdge { h with desc := h.desc.noTables } hA ht h1 hCov

/-- A call into the panic runtime. -/
theorem Here.panicCall (h : Here p S W B m frame callers rty body C bb st)
    (hA : AtTerm p frame body bb) {ops : List Operand} {dst : Place}
    {uw : UnwindAction}
    (ht : bb.terminator = .coreCall .panicAbort ops dst none uw)
    (h1 : panicCallOk (envOf p) body.locals st ops dst uw = true) :
    StepOk p S W ⟨frame :: callers, cm, m⟩ := by
  exact match dst, ops, ht, h1 with
  | ⟨k, _ :: _⟩, _, _, h1 => by injection h1
  | ⟨k, []⟩, [], _, h1 => by
    unfold panicCallOk at h1
    dsimp only at h1
    induction hty : Trusted.MirSemantics.getElem? body.locals k with
    | none => rw [hty] at h1; injection h1
    | some ty => rw [hty] at h1; injection h1
  | ⟨k, []⟩, .copy _ :: _, _, h1 => by
    unfold panicCallOk at h1
    dsimp only at h1
    induction hty : Trusted.MirSemantics.getElem? body.locals k with
    | none => rw [hty] at h1; injection h1
    | some ty => rw [hty] at h1; injection h1
  | ⟨k, []⟩, .move _ :: _, _, h1 => by
    unfold panicCallOk at h1
    dsimp only at h1
    induction hty : Trusted.MirSemantics.getElem? body.locals k with
    | none => rw [hty] at h1; injection h1
    | some ty => rw [hty] at h1; injection h1
  | ⟨k, []⟩, .constant _ :: _ :: _, _, h1 => by
    unfold panicCallOk at h1
    dsimp only at h1
    induction hty : Trusted.MirSemantics.getElem? body.locals k with
    | none => rw [hty] at h1; injection h1
    | some ty => rw [hty] at h1; injection h1
  | ⟨k, []⟩, [.constant c], ht, h1 => by
    unfold panicCallOk at h1
    dsimp only at h1
    induction hty : Trusted.MirSemantics.getElem? body.locals k with
    | none => rw [hty] at h1; injection h1
    | some ty =>
      rw [hty] at h1
      have g3 := bool_and_left h1
      have g2 := bool_and_left g3
      have hT := isNeverTy_eq (bool_and_left g2)
      subst hT
      exact match isLiveSlot_ok h.desc hty (bool_and_right g2),
        strConst_eval h.desc (bool_and_right h1) with
      | ⟨sl, hsl, hLive⟩, ⟨pv, len, m', hE, hV, hF⟩ => by
        have hArgs : evalArgOperandsV2 body.locals frame.locals m
            [.constant c] =
            .ok ([(.ref .shared .str, .slicePtr pv len)], frame.locals,
              m') := by
          unfold evalArgOperandsV2
          rw [hE]
          rfl
        have hStep := step_panicCall (callers := callers) (cm := cm) hA ht rfl
          hty hsl hLive hArgs hV
        exact match panic_done (body := body) cm (bool_and_right g3) hF
              h.below with
        | ⟨o, ho⟩ => by exact .inr ⟨o, hStep.trans ho⟩

/-- `return`. -/
theorem Here.ret (h : Here p S W B m frame callers rty body C bb st)
    (hA : AtTerm p frame body bb) (ht : bb.terminator = .return_)
    (h1 : returnOk body.locals st = true) :
    StepOk p S W ⟨frame :: callers, cm, m⟩ := by
  have hty := h.ok.ret
  exact match h.desc.slots 0 rty hty with
  | ⟨s, sl, hs, hsl, hOk⟩ => by
    unfold returnOk at h1
    rw [hty, hs] at h1
    have hVal : ∃ v, ReturnsVal m rty v sl ∧ ValOk B W rty v := by
      induction s with
      | val a =>
        exact match hOk with
        | ⟨v, hv, hAV⟩ => by
          subst hv
          exact ⟨v, rfl, hAV.free (bool_and_right h1)⟩
      | cell a =>
        exact match cell_load hOk with
        | ⟨aid, v, hv, _, hL, hAV⟩ => by
          subst hv
          exact ⟨v, hL, hAV.free (bool_and_right h1)⟩
      | _ => injection h1
    exact match hVal with
    | ⟨v, hRet, hV⟩ => by
      cases callers with
      | nil =>
        exact .inr (step_return_top hA ht h.clean hty hsl hRet
          (hV.noRef m h.ok.noRef))
      | cons c cs =>
        exact match h.below, h.desc.free with
        | ⟨k, t, cbody, C', st', B', rty', hW, hd, htg, hSys, hCert, hB, hImm,
            hF, hCov, hRest⟩, ⟨m1, hD, hWf, hExt⟩ => by
          have hF1 := hF.transfer hExt hWf
          have hStore : absStore st' k rty .any =
              some (setSlot k (.val .any) st') := by
            unfold absStore
            unfold isImmSlot at hImm
            induction hk : Trusted.MirSemantics.getElem? st' k with
            | none => rw [hk] at hImm; injection hImm
            | some s =>
              rw [hk] at hImm
              induction s with
              | raw => rfl
              | val a => rfl
              | _ => injection hImm
          have hAV : AVOk W B' cbody.locals c.locals rty .any v :=
            ValOk.move h.ok.noRef hV
          exact match absStore_ok hF1 hW.dst hAV hStore with
          | ⟨ls2, m2, hWr, hF2⟩ => by
            refine .inl ⟨_, step_return_caller hA ht h.clean hty hsl hRet hD
              (hV.noRef m1 h.ok.noRef) hd htg hW hWr, ?_⟩
            exact ⟨_, cs, B', rty', rfl,
              Active.jump hSys hCert hB hF2 hCov,
              Callers.congr (f := c) rfl rfl hRest⟩

/-! ## Calls to other bodies -/

theorem unwindAllowed {ps : PanicStrategy} {uw : UnwindAction}
    (h : unwindOk ps uw = true) : callUnwindAllowedV2 ps uw = true := by
  induction uw with
  | cleanup tgt => injection h
  | _ => rfl

/-- A described slot outside memory is not indirect. -/
theorem not_indirect {tys : List MirTy} {ls : List LocalSlot} {k : LocalId}
    (hF : FrameOk W B tys st ls m)
    (hv : isValSlot st k = true ∨ isImmSlot st k = true) :
    localIsIndirectV2 ls k = false := by
  unfold localIsIndirectV2
  induction hl : Trusted.MirSemantics.getElem? ls k with
  | none => rfl
  | some sl =>
    have hLt : k < tys.length := by
      rw [← hF.len]
      exact lt_of_getElem? hl
    exact match getElem?_of_lt hLt with
    | ⟨ty, hty⟩ => by
      exact match hF.slots k ty hty with
      | ⟨s, sl', hs, hl', hOk⟩ => by
        rw [hl] at hl'
        injection hl' with hl'
        subst hl'
        unfold isValSlot isImmSlot at hv
        rw [hs] at hv
        induction s with
        | raw =>
          exact match hOk with
          | ⟨_, ho⟩ => by rw [ho]
        | part _ _ =>
          exact match hOk with
          | ⟨_, _, _, _, _, h2, _⟩ => by rw [h2]
        | val a =>
          exact match hOk with
          | ⟨v, hv', _⟩ => by rw [hv']
        | dead =>
          induction hv with
          | inl hv => injection hv
          | inr hv => injection hv
        | junk =>
          induction hv with
          | inl hv => injection hv
          | inr hv => injection hv
        | cell a =>
          induction hv with
          | inl hv => injection hv
          | inr hv => injection hv
        | either a =>
          induction hv with
          | inl hv => injection hv
          | inr hv => injection hv

theorem not_inPlace {tys : List MirTy} {ls : List LocalSlot}
    (hF : FrameOk W B tys st ls m) (b : Bool) : ∀ {ops : List Operand},
      ops.all (argInSlot st) = true →
      ops.any (fun a => match a with
        | .move place => localIsIndirectV2 ls place.localId
        | .copy place => b && localIsIndirectV2 ls place.localId
        | .constant _ => false) = false
  | [], _ => rfl
  | op :: ops, h => by
    have ih := not_inPlace hF b (ops := ops) (bool_and_right h)
    have h1 := bool_and_left h
    induction op with
    | constant c => exact ih
    | move place =>
      change (localIsIndirectV2 ls place.localId || ops.any _) = false
      rw [not_indirect hF (.inl h1)]
      exact ih
    | copy place =>
      change ((b && localIsIndirectV2 ls place.localId) || ops.any _) = false
      rw [not_indirect hF (.inl h1), Bool.and_false]
      exact ih

theorem checkArgs_of_vals {m : MemoryState} : ∀ {tys : List MirTy}
    {vs : List Val}, ValsOk m W tys vs → checkArgsMatchV2 vs tys = true
  | [], [], _ => rfl
  | [], _ :: _, h => by induction h
  | _ :: _, [], h => by induction h
  | ty :: tys, v :: vs, h => by
    change (checkValV2 v ty && checkArgsMatchV2 vs tys) = true
    rw [ValOk.check h.1, checkArgs_of_vals (tys := tys) (vs := vs) h.2]
    rfl

/-- A call. The callee starts from the memory at the call. -/
theorem Here.call (h : Here p S W B m frame callers rty body C bb st)
    (hAll : acceptAll (envOf p) S = true) (hA : AtTerm p frame body bb)
    {callee : DefId} {ops : List Operand} {dst : Place} {t : BasicBlockId}
    {uw : UnwindAction} {e : Edge}
    (hidx : frame.stmtIdx = bb.statements.length)
    (ht : bb.terminator = .call callee ops dst (some t) uw)
    (hCal : (certOf S callee).isSome = true)
    (h1 : absCall (envOf p) body.locals st callee ops dst t uw = some e)
    (hCov : covers C e.2 e.1 = true) :
    StepOk p S W ⟨frame :: callers, cm, m⟩ := by
  exact match dst, ht, h1 with
  | ⟨k, _ :: _⟩, _, h1 => by injection h1
  | ⟨k, []⟩, ht, h1 => by
    unfold absCall at h1
    dsimp only at h1
    induction hty : Trusted.MirSemantics.getElem? body.locals k with
    | none => rw [hty] at h1; injection h1
    | some dstTy =>
      induction hcb : Trusted.MirSemantics.getElem? (envOf p).bodies callee with
      | none => rw [hty, hcb] at h1; injection h1
      | some cb =>
        induction hargs : absArgs body.locals st ops with
        | none => rw [hty, hcb, hargs] at h1; injection h1
        | some r =>
          exact match r, hargs with
          | (as, st1), hargs => by
            rw [hty, hcb, hargs] at h1
            dsimp only at h1
            induction hret : Trusted.MirSemantics.getElem? cb.locals 0 with
            | none => rw [hret] at h1; injection h1
            | some retTy =>
              induction hts : callTys st1 as with
              | none => rw [hret, hts] at h1; injection h1
              | some ts =>
                rw [hret, hts] at h1
                dsimp only at h1
                induction hg : (unwindOk (envOf p).panicStrategy uw &&
                    moveDefinitelyDisjoint ops ⟨k, []⟩ &&
                    ops.all (argInSlot st) && isImmSlot st k &&
                    isImmSlot st1 k && calleeOk (envOf p) cb &&
                    MirTy.beq retTy dstTy && argTysOk cb ts) with
                | false => rw [hg] at h1; injection h1
                | true =>
                  rw [hg] at h1
                  injection h1 with h1
                  subst h1
                  have hTys' := bool_and_right hg
                  have hNoZip := bool_not_true_eq_false (bool_and_left hTys')
                  have hTys := bool_and_right hTys'
                  have g7 := bool_and_left hg
                  have hRetEq := mirTy_beq_sound _ _ (bool_and_right g7)
                  have g6 := bool_and_left g7
                  have hAdm := bool_and_right g6
                  have g5 := bool_and_left g6
                  have hImm1 := bool_and_right g5
                  have g4 := bool_and_left g5
                  have hImm := bool_and_right g4
                  have g3 := bool_and_left g4
                  have hIn := bool_and_right g3
                  have g2 := bool_and_left g3
                  have hDisj := bool_and_right g2
                  have hUw := bool_and_left g2
                  have t3 := bool_and_left hTys
                  have hDyn := bool_not_true_eq_false (bool_and_right hTys)
                  have hRetag := bool_and_right t3
                  have t2 := bool_and_left t3
                  have hShared := bool_and_right t2
                  have hTsEq := mirTy_beqList_sound _ _ (bool_and_left t2)
                  subst hRetEq
                  subst hTsEq
                  exact match absArgs_ok h.ok.sup h.desc hargs with
                  | ⟨vs, ls1, hE, hF, hArgs, _⟩ => by
                    have hFree := ArgsOk.call hF hts hArgs
                    have hVals := hFree.1
                    have hSpans : spansPairwiseDisjoint (valueAccessSpansList m
                        (paramTys cb) (argValues vs)) = true := by
                      have hNo :=
                        bool_not_true_eq_false (bool_and_right hShared)
                      induction (bool_or_eq_true_iff _ _).mp
                          (bool_and_left hShared) with
                      | inl h1 => exact shared_disjoint m _ h1 hNo
                      | inr h1 => exact oneMut_disjoint h1 hNo hVals
                    exact match isImmSlot_ok hF hty hImm1 with
                    | ⟨o, ho⟩ => by
                      have hReady : ArgsReady m cb vs :=
                        ⟨hDyn, hFree.2, checkArgs_of_vals hVals,
                          hVals.refsValid hRetag, hSpans⟩
                      have hCall : CallReady p body frame ops ⟨k, []⟩ uw callee
                          cb retTy :=
                        ⟨unwindAllowed hUw, hDisj, not_inPlace h.desc _ hIn,
                          not_indirect h.desc (.inr hImm), hty, hcb, hAdm,
                          hret⟩
                      have hStep := step_call (callers := callers) (cm := cm)
                        hA ht hCall hE ho (fun hc => by injection hc) hReady
                      induction hC' : certOf S callee with
                      | none => rw [hC'] at hCal; injection hCal
                      | some C' =>
                        exact match acceptBody_inv
                              (accept_of_certOf hAll hC') with
                        | ⟨cb', rty', hBody⟩ => by
                          have hcb' := hBody.code
                          rw [hcb] at hcb'
                          injection hcb' with hcb'
                          subst hcb'
                          have hrty := hBody.ret
                          rw [hret] at hrty
                          injection hrty with hrty
                          subst hrty
                          have hEntry : FrameOk W m cb.locals (entryState cb)
                              (initLocalsLoop cb (argValues vs) 0 cb.locals)
                              m := by
                            refine entry_frame hF.wf (fun aid i hw => ?_) hVals
                              (fun hz => by rw [hNoZip] at hz; injection hz)
                            exact match hF.wdom aid i hw with
                            | ⟨a, ha⟩ => by
                              exact match hF.ext.keep aid a ha with
                              | ⟨b, hb, _⟩ => by exact ⟨b, hb⟩
                          refine .inl ⟨_, hStep, ?_⟩
                          refine ⟨_, _, m, retTy, rfl,
                            Active.jump (frame := calleeFrame callee cb
                              (argValues vs) ⟨k, []⟩ t) rfl hC' hBody hEntry
                                hBody.entry, ?_⟩
                          exact ⟨k, t, body, C, st1, B, rty,
                            ⟨h.code, ⟨bb, callee, ops, uw, h.block, ht, hidx,
                              hUw⟩, hty⟩, rfl, rfl, h.sys, h.cert, h.ok,
                            hImm1, hF, hCov,
                            Callers.congr (f := frame) rfl rfl h.below⟩

/-! ## All steps -/

/-- Every step of a state that satisfies the invariant keeps it or ends the
execution. -/
theorem inv_step (hAll : acceptAll (envOf p) S = true) {s : State}
    (h : Inv p S W s) : StepOk p S W s := by
  exact match s, h with
  | ⟨_, cm, m⟩, ⟨frame, callers, B, rty, hfr, ⟨body, C, bb, st, hSys, hCert,
      hB, hbb, hCl, hF, hAcc, hLe⟩, hBelow⟩ => by
    dsimp only at hfr hF
    subst hfr
    have hH : Here p S W B m frame callers rty body C bb st :=
      ⟨hSys, hCert, hB, hbb, hCl, hF, hBelow⟩
    induction hs : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx with
    | some stmt => exact hH.stmt hs hAcc
    | none =>
      have hidx : frame.stmtIdx = bb.statements.length := by
        induction Nat.lt_or_ge frame.stmtIdx bb.statements.length with
        | inl hlt =>
          exact match getElem?_of_lt hlt with
          | ⟨x, hx⟩ => by rw [hs] at hx; injection hx
        | inr hge => exact Nat.le_antisymm hLe hge
      have hA : AtTerm p frame body bb :=
        ⟨hH.code, hbb, hs, by rw [hidx]; exact nat_beq_refl _⟩
      rw [hidx, drop_length] at hAcc
      change acceptTerm (envOf p) S C body.locals st bb.terminator = true
        at hAcc
      induction hterm : bb.terminator with
      | return_ =>
        rw [hterm] at hAcc
        exact hH.ret hA hterm hAcc
      | call callee ops dst target uw =>
        rw [hterm] at hAcc
        induction target with
        | none => injection hAcc
        | some t =>
          have h1 := bool_and_left hAcc
          have h2 := bool_and_right hAcc
          induction hc : absCall (envOf p) body.locals st callee ops dst t uw with
          | none => rw [hc] at h2; injection h2
          | some e =>
            rw [hc] at h2
            exact hH.call hAll hA hidx hterm h1 hc h2
      | goto t =>
        rw [hterm] at hAcc
        exact hH.goto hA hterm (bool_and_left hAcc)
      | switchInt discr targets =>
        rw [hterm] at hAcc
        change (match (match absOperand body.locals st discr with
            | some (ty, a, st1) => switchEdges st1 ty a targets
            | none => none) with
          | some es => coversAll C es
          | none => false) = true at hAcc
        induction h1 : absOperand body.locals st discr with
        | none => rw [h1] at hAcc; injection hAcc
        | some r =>
          exact match r, h1 with
          | (ty, a, st1), h1 => by
            rw [h1] at hAcc
            dsimp only at hAcc
            induction h2 : switchEdges st1 ty a targets with
            | none => rw [h2] at hAcc; injection hAcc
            | some es =>
              rw [h2] at hAcc
              exact hH.switch hA hterm h1 h2 hAcc
      | assert cond expected msg t uw =>
        rw [hterm] at hAcc
        change (match (match absOperand body.locals st cond with
            | some (ty, a, st1) =>
              if isBoolTy ty && ((refineBool st1 a (!expected)).isNone ||
                  assertMayFail (envOf p) msg uw) then
                some (edge t (refineBool st1 a expected))
              else none
            | none => none) with
          | some es => coversAll C es
          | none => false) = true at hAcc
        induction h1 : absOperand body.locals st cond with
        | none => rw [h1] at hAcc; injection hAcc
        | some r =>
          exact match r, h1 with
          | (ty, a, st1), h1 => by
            rw [h1] at hAcc
            dsimp only at hAcc
            induction hg : (isBoolTy ty && ((refineBool st1 a (!expected)).isNone ||
                assertMayFail (envOf p) msg uw)) with
            | false => rw [hg] at hAcc; injection hAcc
            | true =>
              rw [hg] at hAcc
              exact hH.assert hA hterm h1 (bool_and_left hg)
                (bool_and_right hg) hAcc
      | coreCall op ops dst target uw =>
        rw [hterm] at hAcc
        induction target with
        | none =>
          induction op with
          | panicAbort => exact hH.panicCall hA hterm hAcc
          | _ => injection hAcc
        | some t =>
          have hAcc' : (match (match absCoreCall (envOf p) body.locals st op ops
              dst t uw with
              | some e => some [e]
              | none => none) with
            | some es => coversAll C es
            | none => false) = true := by
            induction op <;> exact hAcc
          induction hc : absCoreCall (envOf p) body.locals st op ops dst t uw with
          | none => rw [hc] at hAcc'; injection hAcc'
          | some e =>
            rw [hc] at hAcc'
            exact hH.coreCall hA hterm hc (bool_and_left hAcc')
      | _ => rw [hterm] at hAcc; injection hAcc

end

end Anneal.AutoV2
