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
public import Anneal.AutoV2.CoreScalar
public import Anneal.AutoV2.Step
public import Anneal.EquivV2.Jump
public import Anneal.EquivV2.Prepare

public section

/-!
# Calls of core operations (`Anneal.EquivV2.Core`)

Both sides must call the same core operation with the same arguments. The
result, the new memory, and whether the call panics are then the same. Nothing
here depends on what an operation does.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The arguments of a call of a core operation, the type of its result, and the
locals after the arguments were read. The result goes to a local that is not in
memory. -/
@[expose] noncomputable def coreArgs (tys : List MirTy) (es : List Entry)
    (σ : List Loc) (op : CoreCallOp) (ops : List Operand) (dst : Place) :
    Option (List Operand × MirTy × List Loc) :=
  match bodyFree op, dst.projection,
      nth tys dst.localId, rnArgs (renOf es σ) ops with
  | true, [], some d, some (ops', js) =>
    match nth (takeOut js σ) dst.localId with
    | some l =>
      match isOpen es l with
      | true => some (ops', d, takeOut js σ)
      | false => none
    | none => none
  | _, _, _, _ => none

/-- The effect of a call of a core operation. -/
@[expose] noncomputable def prepCore (tys : List MirTy) (es : List Entry)
    (σ : List Loc) (op : CoreCallOp) (ops : List Operand) (dst : Place) :
    Option Prep :=
  match coreArgs tys es σ op ops dst with
  | some (as, d, σ') => some ⟨es, .core op as d, fun i es₃ =>
      some (es₃, putAt dst.localId (.at i) σ')⟩
  | none => none

section
variable {vt : List VTableDesc} {p : Program} {body : Body}
  {frame : FrameState} {callers : List FrameState} {cm : CallerMemory}
  {m : MemoryState} {es : List Entry} {ρ : List LocalSlot} {bb : BasicBlock}
  {σ : List Loc}

/-- What a core call that does not fault did. -/
theorem core_inv {op : CoreCallOp} {ops : List Operand} {dst : Place}
    {t : BasicBlockId} {uw : UnwindAction} {d : MirTy}
    (h : AutoV2.AtTerm p frame body bb)
    (ht : bb.terminator = .coreCall op ops dst (some t) uw)
    (hP : dst.projection = [])
    (hTy : Trusted.MirSemantics.getElem? body.locals dst.localId = some d)
    (hN : NoFault p ⟨frame :: callers, cm, m⟩) :
    ∃ args ls1 m1, evalArgOperandsV2 body.locals frame.locals m ops =
        .ok (args, ls1, m1) ∧
      evalStepV2 p ⟨frame :: callers, cm, m⟩ =
        (AutoV2.coreOut body ls1 m1 dst d t uw
          (AutoV2.coreExec body m1 op args d)).step p body frame callers cm := by
  have hP' : (!dst.projection.isEmpty) = false := by rw [hP]; rfl
  have hEdge : AutoV2.panicEdge bb.terminator = some uw := by rw [ht]; rfl
  cases hAdm : coreCallOperandsAdmittedV2 frame.locals op ops dst with
  | false =>
    refine absurd (term_fault h hEdge ?_ fun hps => ?_) (hN .unsupported)
    · unfold evalTerminatorV2; rw [ht]; dsimp only; rw [hP', hAdm]; rfl
    · unfold evalUnwindableTermWithCallersV2
      rw [hps, ht]; dsimp only; rw [hP', hAdm]; rfl
  | true =>
    cases hA : evalArgOperandsV2 body.locals frame.locals m ops with
    | error k =>
      refine absurd (term_fault h hEdge ?_ fun hps => ?_) (hN k)
      · unfold evalTerminatorV2; rw [ht]; dsimp only
        rw [hP', hAdm, hTy]; dsimp only; rw [hA]; rfl
      · unfold evalUnwindableTermWithCallersV2
        rw [hps, ht]; dsimp only
        rw [hP', hAdm, hTy]; dsimp only; rw [hA]; rfl
    | ok q =>
      exact match q, hA with
      | (args, ls1, m1), hA => by
        cases hS : Trusted.MirSemantics.getElem? ls1 dst.localId with
        | none =>
          refine absurd (term_fault h hEdge ?_ fun hps => ?_)
            (hN .unsupported)
          · unfold evalTerminatorV2; rw [ht]; dsimp only
            rw [hP', hAdm, hTy]; dsimp only; rw [hA]; dsimp only
            rw [hS]; rfl
          · unfold evalUnwindableTermWithCallersV2
            rw [hps, ht]; dsimp only
            rw [hP', hAdm, hTy]; dsimp only; rw [hA]; dsimp only
            rw [hS]; rfl
        | some sl =>
          have hLive : sl ≠ .dead := by
            intro hc
            subst hc
            refine absurd (term_fault h hEdge ?_ fun hps => ?_)
              (hN .undefined)
            · unfold evalTerminatorV2; rw [ht]; dsimp only
              rw [hP', hAdm, hTy]; dsimp only; rw [hA]; dsimp only
              rw [hS]; rfl
            · unfold evalUnwindableTermWithCallersV2
              rw [hps, ht]; dsimp only
              rw [hP', hAdm, hTy]; dsimp only; rw [hA]; dsimp only
              rw [hS]; rfl
          exact ⟨args, ls1, m1, rfl,
            AutoV2.step_core h ht hP hAdm hTy hA hS hLive⟩

/-- The parts of `coreArgs`. -/
theorem coreArgs_inv {tys : List MirTy} {op : CoreCallOp} {ops : List Operand}
    {dst : Place} {q : List Operand × MirTy × List Loc}
    (h : coreArgs tys es σ op ops dst = some q) :
    ∃ d ops' js l, bodyFree op = true ∧ dst.projection = [] ∧
      Trusted.MirSemantics.getElem? tys dst.localId = some d ∧
      rnArgs (renOf es σ) ops = some (ops', js) ∧
      Trusted.MirSemantics.getElem? (takeOut js σ) dst.localId = some l ∧
      isOpen es l = true ∧ q = (ops', d, takeOut js σ) := by
  unfold coreArgs at h
  cases h1 : bodyFree op with
  | false => rw [h1] at h; injection h
  | true =>
    cases h2 : dst.projection with
    | cons p ps => rw [h1, h2] at h; injection h
    | nil =>
      cases h3 : Trusted.MirSemantics.getElem? tys dst.localId with
      | none => rw [h1, h2, nth_eq, h3] at h; injection h
      | some d =>
        cases h4 : rnArgs (renOf es σ) ops with
        | none => rw [h1, h2, nth_eq, h3, h4] at h; injection h
        | some q =>
          exact match q, h4 with
          | (ops', js), h4 => by
            rw [h1, h2, nth_eq, h3, h4] at h
            dsimp only at h
            cases h5 : Trusted.MirSemantics.getElem? (takeOut js σ)
                dst.localId with
            | none => rw [nth_eq, h5] at h; injection h
            | some l =>
              rw [nth_eq, h5] at h
              dsimp only at h
              cases h6 : isOpen es l with
              | false => rw [h6] at h; injection h
              | true =>
                rw [h6] at h
                injection h with h
                exact ⟨d, ops', js, l, rfl, rfl, rfl, rfl, h5, h6, h.symm⟩

/-- The parts of `prepCore`. -/
theorem prepCore_inv {tys : List MirTy} {op : CoreCallOp} {ops : List Operand}
    {dst : Place} {P : Prep} (h : prepCore tys es σ op ops dst = some P) :
    ∃ d ops' js l, bodyFree op = true ∧ dst.projection = [] ∧
      Trusted.MirSemantics.getElem? tys dst.localId = some d ∧
      rnArgs (renOf es σ) ops = some (ops', js) ∧
      Trusted.MirSemantics.getElem? (takeOut js σ) dst.localId = some l ∧
      isOpen es l = true ∧
      P = ⟨es, .core op ops' d, fun i es₃ =>
        some (es₃, putAt dst.localId (.at i) (takeOut js σ))⟩ := by
  unfold prepCore at h
  cases hq : coreArgs tys es σ op ops dst with
  | none => rw [hq] at h; injection h
  | some q =>
    exact match coreArgs_inv hq with
    | ⟨d, ops', js, l, h1, h2, h3, h4, h5, h6, h7⟩ => by
      subst h7
      rw [hq] at h
      injection h with h
      exact ⟨d, ops', js, l, h1, h2, h3, h4, h5, h6, h.symm⟩

/-- What a core call that does not fault did, in terms of the table. -/
theorem coreArgs_ok (hV : body.vtables = vt) {op : CoreCallOp}
    {ops : List Operand} {k : LocalId} {t : BasicBlockId} {uw : UnwindAction}
    (h : AutoV2.AtTerm p frame body bb)
    (ht : bb.terminator = .coreCall op ops ⟨k, []⟩ (some t) uw)
    (hT : TableOk vt m es ρ)
    (hTr : Tracks body.locals frame.locals σ (tysOf es) ρ)
    {as : List Operand} {d : MirTy} {σ' : List Loc}
    (hp : coreArgs body.locals es σ op ops ⟨k, []⟩ = some (as, d, σ'))
    (hN : NoFault p ⟨frame :: callers, cm, m⟩) :
    ∃ vs, (∀ (τ' : List MirTy) (ρ' : List LocalSlot), Grows (tysOf es) τ' →
        Grows ρ ρ' → evalArgOperandsV2 τ' ρ' m as = .ok (vs, ρ', m)) ∧
      ((∃ v m' ls', coreRun vt m op vs d = .ok v m' ∧
          checkValV2 v d = true ∧
          evalStepV2 p ⟨frame :: callers, cm, m⟩ =
            .step (AutoV2.jumpState frame callers ls' m' cm t) ∧
          ∀ {n : Nat} {τ' : List MirTy} {ρ' : List LocalSlot},
            Grows (tysOf es) τ' → Grows ρ ρ' →
            Trusted.MirSemantics.getElem? τ' n = some d →
            Trusted.MirSemantics.getElem? ρ' n =
              some (.immediate (some v)) →
            Tracks body.locals ls' (putAt k (.at n) σ') τ' ρ') ∨
        (coreRun vt m op vs d = .panicked ∧
          ∃ frame', evalStepV2 p ⟨frame :: callers, cm, m⟩ =
            AutoV2.afterPanic p body frame' callers m cm uw)) := by
  exact match coreArgs_inv hp with
  | ⟨d', ops', js, l, h1, _, h3, h4, h5, h6, h7⟩ => by
    injection h7 with h8 h7
    injection h7 with h9 h10
    subst h8
    subst h9
    subst h10
    exact match core_inv h ht rfl h3 hN with
    | ⟨args, ls1, m1, hA, hStep⟩ => by
      have hSees := fun {τ' : List MirTy} {ρ' : List LocalSlot}
        (hτ : Grows (tysOf es) τ') (hρ : Grows ρ ρ') => hTr.sees hT hτ hρ
      have hR := args_rn (hSees (Grows.refl _) (Grows.refl _)) h4
        (.inl rfl) hA
      have hm := hR.1
      subst hm
      have hMoved := hTr.moved hR.2.1
      rw [coreExec_run h1, hV] at hStep
      refine ⟨args, fun τ' ρ' hτ hρ =>
        (args_rn (hSees hτ hρ) h4 (.inl rfl) hA).2.2, ?_⟩
      cases hO : coreRun vt m1 op args d with
      | fault e =>
        rw [hO] at hStep
        exact absurd hStep (hN e)
      | panicked =>
        rw [hO] at hStep
        exact .inr ⟨rfl, _, hStep⟩
      | ok v m2 =>
        rw [hO] at hStep
        unfold AutoV2.coreOut at hStep
        dsimp only at hStep
        cases hW : writePlaceV2 body.locals ls1 m2 ⟨k, []⟩ d v with
        | error e =>
          rw [hW] at hStep
          exact absurd hStep (hN e)
        | ok q =>
          exact match q, hW with
          | (ls2, m3), hW => by
            rw [hW] at hStep
            have hW' : writePlaceDestV2 ls1 m2 (.local k) d v =
              .ok (ls2, m3) := hW
            exact match isOpen_ok hT hMoved h5 h6 with
            | ⟨o, ho⟩ => by
              have hw := write_open ho hW'
              have hm := hw.1
              subst hm
              exact .inl ⟨v, m3, ls2, rfl, hw.2.1, hStep,
                fun hτ hρ hTy hSlot => (hMoved.grow hτ hρ).put hw.2.2
                  ⟨d, _, h3, hTy, (AutoV2.setElem?_some hw.2.2).1, hSlot⟩⟩

/-- A core call that does not fault has the effect that `prepCore` finds, or it
panics and the effect has no result. -/
theorem prepCore_ok (hV : body.vtables = vt) {op : CoreCallOp}
    {ops : List Operand} {dst : Place} {t : BasicBlockId} {uw : UnwindAction}
    (h : AutoV2.AtTerm p frame body bb)
    (ht : bb.terminator = .coreCall op ops dst (some t) uw)
    (hT : TableOk vt m es ρ)
    (hTr : Tracks body.locals frame.locals σ (tysOf es) ρ) {P : Prep}
    (hp : prepCore body.locals es σ op ops dst = some P)
    (hN : NoFault p ⟨frame :: callers, cm, m⟩) :
    (∃ m' ls', evalStepV2 p ⟨frame :: callers, cm, m⟩ =
        .step (AutoV2.jumpState frame callers ls' m' cm t) ∧
      P.Ok vt body.locals m es ρ m' ls') ∨
    ((∃ frame', evalStepV2 p ⟨frame :: callers, cm, m⟩ =
        AutoV2.afterPanic p body frame' callers m cm uw) ∧
      ∀ (τ' : List MirTy) (ρ' : List LocalSlot), Grows (tysOf P.es) τ' →
        Grows ρ ρ' → P.eff.run vt m τ' ρ' = none) := by
  have hProj : dst.projection = [] := match prepCore_inv hp with
    | ⟨_, _, _, _, _, h2, _⟩ => h2
  cases dst with
  | mk k ps =>
  have hProj : ps = [] := hProj
  subst hProj
  unfold prepCore at hp
  cases hq : coreArgs body.locals es σ op ops ⟨k, []⟩ with
  | none => rw [hq] at hp; injection hp
  | some q =>
  exact match q, hq with
  | (as, d, σ'), hq => by
    rw [hq] at hp
    injection hp with hp
    subst hp
    exact match coreArgs_ok (callers := callers) (cm := cm) hV h ht hT hTr hq
        hN with
    | ⟨vs, hArgs, .inr ⟨hO, hStep⟩⟩ => by
      refine .inr ⟨hStep, fun τ' ρ' hτ hρ => ?_⟩
      unfold Eff.run
      dsimp only
      rw [hArgs τ' ρ' hτ hρ]
      dsimp only
      rw [hO]
    | ⟨vs, hArgs, .inl ⟨v, m', ls', hO, hv, hStep, hPut⟩⟩ => by
      refine .inl ⟨m', ls', hStep, ρ, some (.immediate (some v)), hT,
        Grows.refl _, Grows.refl _, fun τ' ρ' hτ hρ => ?_,
        fun {i es₃ es₄ ρ₃ σ₄} hT3 hτ hρ hNew hPost => ?_⟩
      · unfold Eff.run
        dsimp only
        rw [hArgs τ' ρ' hτ hρ]
        dsimp only
        rw [hO]
        dsimp only
        rw [hv]
      · injection hPost with hPost
        injection hPost with h8 h9
        subst h8
        subst h9
        have hN' := hNew rfl
        exact ⟨ρ₃, hT3, hPut hτ hρ hN'.1 hN'.2, Grows.refl _, Grows.refl _⟩

end

end Anneal.EquivV2
