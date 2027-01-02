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
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Entry
public import Anneal.AutoV2.Ints
public import Anneal.AutoV2.Step
public import Anneal.AutoV2.StepCall
public import Anneal.EquivV2.Args
public import Anneal.EquivV2.Jump
public import Anneal.EquivV2.Silent

public section

/-!
# Calls and returns that do not fault (`Anneal.EquivV2.Calls`)
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- One side of a call: the arguments, the type of the result, and the locals
while the callee runs. -/
@[expose] noncomputable def prepCall (tys : List MirTy) (es : List Entry)
    (σ : List Loc) (ops : List Operand) (dst : Place) :
    Option (List Operand × MirTy × List Loc) :=
  match dst.projection, nth tys dst.localId,
      rnArgs (renOf es σ) ops with
  | [], some d, some (ops', js) =>
    match nth (takeOut js σ) dst.localId with
    | some l =>
      match isOpen es l with
      | true => some (ops', d, takeOut js σ)
      | false => none
    | none => none
  | _, _, _ => none

section
variable {p : Program} {body : Body} {frame : FrameState}
  {callers : List FrameState} {cm : CallerMemory} {m : MemoryState}
  {bb : BasicBlock}

/-- What a call that does not fault did. -/
structure Called (p : Program) (body : Body) (frame : FrameState)
    (callers : List FrameState) (cm : CallerMemory) (m : MemoryState)
    (callee : DefId) (ops : List Operand) (k : LocalId) (t : BasicBlockId)
    (cb : Body) (args : List (MirTy × Val)) (ls1 : List LocalSlot)
    (m1 : MemoryState) (d : MirTy) : Prop where
  code : Trusted.MirSemantics.getElem? p.bodies callee = some cb
  passed : evalArgOperandsV2 body.locals frame.locals m ops =
    .ok (args, ls1, m1)
  dst : Trusted.MirSemantics.getElem? body.locals k = some d
  ret : Trusted.MirSemantics.getElem? cb.locals 0 = some d
  typed : typedArgsMatchV2 args (AutoV2.paramTys cb) = true
  check : checkArgsMatchV2 (argValues args) (AutoV2.paramTys cb) = true
  valid : tyListHasDynV2 (AutoV2.paramTys cb) = false →
    refsValidInMemList m1 (AutoV2.paramTys cb) (argValues args) = true
  step : evalStepV2 p ⟨frame :: callers, cm, m⟩ =
    .step ⟨AutoV2.calleeFrame callee cb (argValues args) ⟨k, []⟩ t ::
      { frame with locals := ls1 } :: callers, cm, m1⟩

theorem call_inv (h : AutoV2.AtTerm p frame body bb) {callee : DefId}
    {ops : List Operand} {k : LocalId} {t : BasicBlockId} {uw : UnwindAction}
    (ht : bb.terminator = .call callee ops ⟨k, []⟩ (some t) uw)
    (hN : NoFault p ⟨frame :: callers, cm, m⟩) :
    ∃ cb args ls1 m1 d,
      Called p body frame callers cm m callee ops k t cb args ls1 m1 d := by
  have hE : evalStepV2 p ⟨frame :: callers, cm, m⟩ =
      evalCallV2 p body frame callers m cm callee ops ⟨k, []⟩ (some t) uw := by
    unfold evalStepV2
    dsimp only
    rw [h.code]
    dsimp only
    rw [h.block]
    dsimp only
    rw [h.done, h.idx, ht]
    rfl
  have hBad : ∀ {e : FaultKind}, evalCallV2 p body frame callers m cm callee
      ops ⟨k, []⟩ (some t) uw = .fault e → False :=
    fun hc => hN _ (hE.trans hc)
  unfold evalCallV2 evalCallWithV2 at hE hBad
  dsimp only at hE hBad
  induction h1 : callUnwindAllowedV2 p.panicStrategy uw with
  | false => rw [h1] at hBad; exact (hBad rfl).elim
  | true =>
  rw [h1] at hE hBad
  dsimp only at hE hBad
  induction h2 : !moveDefinitelyDisjoint ops ⟨k, []⟩ with
  | true => rw [h2] at hBad; exact (hBad rfl).elim
  | false =>
  rw [h2] at hE hBad
  induction h3 : callInPlaceArgsV2 frame.locals ops with
  | true => rw [h3] at hBad; exact (hBad rfl).elim
  | false =>
  rw [h3] at hE hBad
  induction h4 : localIsIndirectV2 frame.locals k with
  | true => rw [h4] at hBad; exact (hBad rfl).elim
  | false =>
  rw [h4] at hE hBad
  induction h5 : Trusted.MirSemantics.getElem? body.locals k with
  | none => rw [h5] at hBad; exact (hBad rfl).elim
  | some d =>
  induction h6 : Trusted.MirSemantics.getElem? p.bodies callee with
  | none => rw [h5, h6] at hBad; exact (hBad rfl).elim
  | some cb =>
  rw [h5, h6] at hE hBad
  dsimp only at hE hBad
  induction h7 : !bodyCallAdmittedWithProgramV2 p cb with
  | true => rw [h7] at hBad; exact (hBad rfl).elim
  | false =>
  rw [h7] at hE hBad
  induction h8 : Trusted.MirSemantics.getElem? cb.locals 0 with
  | none => rw [h8] at hBad; exact (hBad rfl).elim
  | some rty =>
  rw [h8] at hE hBad
  dsimp only at hE hBad
  induction h9 : MirTy.beq rty d with
  | false => rw [h9] at hBad; exact (hBad rfl).elim
  | true =>
  rw [h9] at hE hBad
  have hd := AutoV2.mirTy_beq_sound _ _ h9
  subst hd
  induction h10 : evalArgOperandsV2 body.locals frame.locals m ops with
  | error e => rw [h10] at hBad; exact (hBad rfl).elim
  | ok q =>
  exact match q, h10 with
  | (args, ls1, m1), h10 => by
    rw [h10] at hE hBad
    dsimp only at hE hBad
    have hRest : ∀ {b : Bool} {k' : FaultKind}, (b = false →
          tyListHasDynV2 (AutoV2.paramTys cb) = false →
          refsValidInMemList m1 (AutoV2.paramTys cb) (argValues args) = true) →
        evalStepV2 p ⟨frame :: callers, cm, m⟩ =
        (if (!typedArgsMatchV2 args (AutoV2.paramTys cb) ||
            !checkArgsMatchV2 (argValues args) (AutoV2.paramTys cb)) = true then
          .fault .unsupported
        else if b = true then .fault k'
        else .step ⟨AutoV2.calleeFrame callee cb (argValues args) ⟨k, []⟩ t ::
          { frame with locals := ls1 } :: callers, cm, m1⟩) →
        ∃ cb args ls1 m1 d,
          Called p body frame callers cm m callee ops k t cb args ls1 m1 d := by
      intro b k' hb hE
      induction h12 : !typedArgsMatchV2 args (AutoV2.paramTys cb) ||
          !checkArgsMatchV2 (argValues args) (AutoV2.paramTys cb) with
      | true => rw [h12] at hE; exact absurd hE (hN _)
      | false =>
        rw [h12] at hE
        have hTyped := bool_not_false_eq_true (bool_or_eq_false h12).1
        have hCheck := bool_not_false_eq_true (bool_or_eq_false h12).2
        induction b with
        | true => exact absurd hE (hN _)
        | false =>
          exact ⟨cb, args, ls1, m1, rty, h6, h10, h5, h8, hTyped, hCheck,
            hb rfl, hE⟩
    induction h11 : Trusted.MirSemantics.getElem? ls1 k with
    | none => rw [h11] at hBad; exact (hBad rfl).elim
    | some sl =>
      rw [h11] at hE hBad
      induction sl with
      | dead => exact (hBad rfl).elim
      | _ =>
        exact hRest (fun hb hDyn => by
          have hb := (bool_or_eq_false hb).1
          have hDyn : tyListHasDynV2 ((cb.locals.drop 1).take
            cb.argumentCount) = false := hDyn
          rw [hDyn] at hb
          exact bool_not_false_eq_true hb) hE

/-- The value that a frame returns. -/
@[expose] noncomputable def returned (m : MemoryState) (ty : MirTy)
    (ls : List LocalSlot) : Except FaultKind Val :=
  match Trusted.MirSemantics.getElem? ls 0 with
  | some (.immediate (some v)) => .ok v
  | some (.immediate none) | some .dead | some (.partialTuple _)
  | some (.movedEnumDiscr _) => .error .undefined
  | some (.indirect mplace) =>
    match loadIndirectV2 m ty mplace with
    | .ok (some v) => .ok v
    | .ok none => .error .undefined
    | .error k => .error k
  | none => .error .unsupported

/-- What a return from the entry body did, if it did not fault. -/
theorem return_top_inv (h : AutoV2.AtTerm p frame body bb)
    (ht : bb.terminator = .return_) (hN : NoFault p ⟨[frame], cm, m⟩) :
    ∃ ty v, Trusted.MirSemantics.getElem? body.locals 0 = some ty ∧
      returned m ty frame.locals = .ok v ∧
      evalStepV2 p ⟨[frame], cm, m⟩ = .done (.returned
        ⟨v, extractReturnMemoryV2 cm m frame.locals⟩) := by
  have hE : evalStepV2 p ⟨[frame], cm, m⟩ =
      evalTerminatorV2 body bb frame m cm p.panicStrategy
        p.hasLocalPanicHandler p.overflowChecks := by
    unfold evalStepV2
    dsimp only
    rw [h.code]
    dsimp only
    rw [h.block]
    dsimp only
    rw [h.done, h.idx, ht]
    rfl
  unfold evalTerminatorV2 at hE
  rw [ht] at hE
  dsimp only at hE
  induction h1 : bb.cleanup with
  | true => rw [h1] at hE; exact absurd hE (hN _)
  | false =>
  rw [h1] at hE
  induction h2 : Trusted.MirSemantics.getElem? body.locals 0 with
  | none => rw [h2] at hE; exact absurd hE (hN _)
  | some ty =>
  rw [h2] at hE
  have hLast : ∀ {b b' : Bool} {e : FaultKind} {o : TerminalOut},
      evalStepV2 p ⟨[frame], cm, m⟩ = (if b = true then .fault .unsupported
        else if b' = true then .fault e else .done o) →
      evalStepV2 p ⟨[frame], cm, m⟩ = .done o := by
    intro b b' e o hE
    induction b with
    | true => exact absurd hE (hN _)
    | false =>
      induction b' with
      | true => exact absurd hE (hN _)
      | false => exact hE
  induction hs : Trusted.MirSemantics.getElem? frame.locals 0 with
  | none => rw [hs] at hE; exact absurd hE (hN _)
  | some sl =>
    rw [hs] at hE
    induction sl with
    | immediate o =>
      induction o with
      | none => exact absurd hE (hN _)
      | some v =>
        exact ⟨ty, v, rfl, by unfold returned; rw [hs], hLast hE⟩
    | indirect mp =>
      dsimp only at hE
      induction hl : loadIndirectV2 m ty mp with
      | error k => rw [hl] at hE; exact absurd hE (hN _)
      | ok o =>
        rw [hl] at hE
        induction o with
        | none => exact absurd hE (hN _)
        | some v =>
          exact ⟨ty, v, rfl, by unfold returned; rw [hs]; dsimp only; rw [hl],
            hLast hE⟩
    | _ => exact absurd hE (hN _)

/-- What a return to a caller did, if it did not fault. -/
theorem return_caller_inv (h : AutoV2.AtTerm p frame body bb)
    (ht : bb.terminator = .return_) {c : FrameState} {cs : List FrameState}
    (hN : NoFault p ⟨frame :: c :: cs, cm, m⟩) {cbody : Body}
    {cbb : BasicBlock} {callee : DefId} {args : List Operand} {k : LocalId}
    {t : BasicBlockId} {uw : UnwindAction} {d : MirTy}
    (hc : activeFrameBody p c = some cbody)
    (hb : Trusted.MirSemantics.getElem? cbody.basicBlocks c.blockIdx =
      some cbb)
    (hct : cbb.terminator = .call callee args ⟨k, []⟩ (some t) uw)
    (hDst : frame.retDst? = some ⟨k, []⟩) (hTgt : frame.retTarget? = some t)
    (hd : Trusted.MirSemantics.getElem? cbody.locals k = some d) :
    ∃ ty v m1 ls2 m2, Trusted.MirSemantics.getElem? body.locals 0 = some ty ∧
      returned m ty frame.locals = .ok v ∧
      deallocateFrameLocalsV2 m frame.locals = .ok m1 ∧
      writePlaceDestV2 c.locals m1 (.local k) d v = .ok (ls2, m2) ∧
      evalStepV2 p ⟨frame :: c :: cs, cm, m⟩ =
        .step ⟨AutoV2.resumed c ls2 t :: cs, cm, m2⟩ := by
  have hE : evalStepV2 p ⟨frame :: c :: cs, cm, m⟩ =
      evalReturnToCallerV2 p body bb frame c cs m cm := by
    unfold evalStepV2
    dsimp only
    rw [h.code]
    dsimp only
    rw [h.block]
    dsimp only
    rw [h.done, h.idx, ht]
    rfl
  unfold evalReturnToCallerV2 at hE
  induction h1 : bb.cleanup with
  | true => rw [h1] at hE; exact absurd hE (hN _)
  | false =>
  rw [h1] at hE
  induction h2 : Trusted.MirSemantics.getElem? body.locals 0 with
  | none => rw [h2] at hE; exact absurd hE (hN _)
  | some ty =>
  rw [h2] at hE
  have hLast : ∀ {b b' : Bool} {e : FaultKind} {m1 : MemoryState} {v : Val},
      evalStepV2 p ⟨frame :: c :: cs, cm, m⟩ =
        (if b = true then .fault e
          else if b' = true then .fault .unsupported
          else match writePlaceV2 cbody.locals c.locals m1 ⟨k, []⟩ d v with
            | .error k => .fault k
            | .ok (locals2, mem2) => .step ⟨{
                c with blockIdx := t, stmtIdx := 0, locals := locals2 } :: cs,
                cm, mem2⟩) →
      ∃ ls2 m2, writePlaceDestV2 c.locals m1 (.local k) d v = .ok (ls2, m2) ∧
        evalStepV2 p ⟨frame :: c :: cs, cm, m⟩ =
          .step ⟨AutoV2.resumed c ls2 t :: cs, cm, m2⟩ := by
    intro b b' e m1 v hE
    induction b with
    | true => exact absurd hE (hN _)
    | false =>
      induction b' with
      | true => exact absurd hE (hN _)
      | false =>
        induction hW : writePlaceV2 cbody.locals c.locals m1 ⟨k, []⟩ d v with
        | error e => rw [hW] at hE; exact absurd hE (hN _)
        | ok q =>
          exact match q, hW with
          | (ls2, m2), hW => by rw [hW] at hE; exact ⟨ls2, m2, hW, hE⟩
  have hEnd : ∀ {m1 : MemoryState} {v : Val},
      returned m ty frame.locals = .ok v →
      deallocateFrameLocalsV2 m frame.locals = .ok m1 →
      (∃ ls2 m2, writePlaceDestV2 c.locals m1 (.local k) d v =
          .ok (ls2, m2) ∧ evalStepV2 p ⟨frame :: c :: cs, cm, m⟩ =
            .step ⟨AutoV2.resumed c ls2 t :: cs, cm, m2⟩) →
      ∃ ty' v m1 ls2 m2, some ty = some ty' ∧
        returned m ty' frame.locals = .ok v ∧
        deallocateFrameLocalsV2 m frame.locals = .ok m1 ∧
        writePlaceDestV2 c.locals m1 (.local k) d v = .ok (ls2, m2) ∧
        evalStepV2 p ⟨frame :: c :: cs, cm, m⟩ =
          .step ⟨AutoV2.resumed c ls2 t :: cs, cm, m2⟩ :=
    fun h3 h4 h5 => match h5 with
      | ⟨ls2, m2, h6, h7⟩ => ⟨ty, _, _, ls2, m2, rfl, h3, h4, h6, h7⟩
  induction hs : Trusted.MirSemantics.getElem? frame.locals 0 with
  | none => rw [hs] at hE; exact absurd hE (hN _)
  | some sl =>
    rw [hs] at hE
    induction sl with
    | immediate o =>
      induction o with
      | none => exact absurd hE (hN _)
      | some v =>
        change _ = (match deallocateFrameLocalsV2 m frame.locals with
          | .error k => _
          | .ok mem1 => _) at hE
        induction h4 : deallocateFrameLocalsV2 m frame.locals with
        | error k => rw [h4] at hE; exact absurd hE (hN _)
        | ok m1 =>
        rw [h4] at hE
        dsimp only at hE
        rw [hDst, hTgt] at hE
        dsimp only at hE
        rw [hc] at hE
        dsimp only at hE
        rw [hb] at hE
        dsimp only at hE
        rw [hct] at hE
        dsimp only at hE
        rw [hd] at hE
        have hR := hEnd (by unfold returned; rw [hs]) h4 (hLast hE)
        rw [h4] at hR
        exact hR
    | indirect mp =>
      dsimp only at hE
      induction hl : loadIndirectV2 m ty mp with
      | error k => rw [hl] at hE; exact absurd hE (hN _)
      | ok o =>
        rw [hl] at hE
        induction o with
        | none => exact absurd hE (hN _)
        | some v =>
          change _ = (match deallocateFrameLocalsV2 m frame.locals with
            | .error k => _
            | .ok mem1 => _) at hE
          induction h4 : deallocateFrameLocalsV2 m frame.locals with
          | error k => rw [h4] at hE; exact absurd hE (hN _)
          | ok m1 =>
          rw [h4] at hE
          dsimp only at hE
          rw [hDst, hTgt] at hE
          dsimp only at hE
          rw [hc] at hE
          dsimp only at hE
          rw [hb] at hE
          dsimp only at hE
          rw [hct] at hE
          dsimp only at hE
          rw [hd] at hE
          have hR := hEnd (by unfold returned; rw [hs]; dsimp only; rw [hl])
            h4 (hLast hE)
          rw [h4] at hR
          exact hR
    | _ => exact absurd hE (hN _)

/-- One side of a call: the arguments are read from the table, and memory stays
unchanged. -/
theorem prepCall_ok {vt : List VTableDesc} {es : List Entry}
    {ρ : List LocalSlot} {σ σ' : List Loc} {ops ops' : List Operand}
    {k : LocalId} {d : MirTy} (hT : TableOk vt m es ρ)
    (hTr : Tracks body.locals frame.locals σ (tysOf es) ρ)
    (hp : prepCall body.locals es σ ops ⟨k, []⟩ = some (ops', d, σ'))
    {args : List (MirTy × Val)} {ls1 : List LocalSlot} {m1 : MemoryState}
    (hA : evalArgOperandsV2 body.locals frame.locals m ops =
      .ok (args, ls1, m1)) :
    m1 = m ∧ Trusted.MirSemantics.getElem? body.locals k = some d ∧
      evalArgOperandsV2 (tysOf es) ρ m ops' = .ok (args, ρ, m) ∧
      Tracks body.locals ls1 σ' (tysOf es) ρ ∧
      ∃ o, Trusted.MirSemantics.getElem? ls1 k = some (.immediate o) := by
  unfold prepCall at hp
  dsimp only at hp
  induction h1 : Trusted.MirSemantics.getElem? body.locals k with
  | none => rw [nth_eq, h1] at hp; injection hp
  | some d' =>
    induction h2 : rnArgs (renOf es σ) ops with
    | none => rw [nth_eq, h1, h2] at hp; injection hp
    | some q =>
      exact match q, h2 with
      | (ops'', js), h2 => by
        rw [nth_eq, h1, h2] at hp
        dsimp only at hp
        induction h3 : Trusted.MirSemantics.getElem? (takeOut js σ) k with
        | none => rw [nth_eq, h3] at hp; injection hp
        | some l =>
          rw [nth_eq, h3] at hp
          dsimp only at hp
          induction h4 : isOpen es l with
          | false => rw [h4] at hp; injection hp
          | true =>
            rw [h4] at hp
            injection hp with hp
            injection hp with h5 hp
            injection hp with h6 h7
            subst h5
            subst h6
            subst h7
            have hR := args_rn (hTr.sees hT (Grows.refl _) (Grows.refl _)) h2
              (.inl rfl) hA
            have hM := hTr.moved hR.2.1
            exact ⟨hR.1, rfl, hR.2.2, hM, isOpen_ok hT hM h3 h4⟩

end

end Anneal.EquivV2
