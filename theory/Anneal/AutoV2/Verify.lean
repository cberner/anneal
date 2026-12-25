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
public import Anneal.MirWp.Scalars
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Entry
public import Anneal.AutoV2.EntryArgs
public import Anneal.AutoV2.EntryApart
public import Anneal.AutoV2.OwnerArgs
public import Anneal.AutoV2.Panic
public import Anneal.AutoV2.Check
public import Anneal.AutoV2.Sound
public import Anneal.AutoV2.Preserve
public import Anneal.AutoV2.PreserveCall

public section

/-!
# Safety of accepted bodies (`Anneal.AutoV2.Verify`)

`bodyVerified_of_accept` is the theorem behind the generated safety proofs.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- An execution is well formed if some invariant holds initially, and every
step of a state that satisfies it keeps it or ends the execution. -/
theorem wellFormed_of_inv {p : Program} {q : Query} {I : State → Prop}
    {s₀ : State} (hInit : initStateV2 p q = .ok s₀) (h0 : I s₀)
    (hStep : ∀ s, I s → (∃ s', evalStepV2 p s = .step s' ∧ I s') ∨
      ∃ o, evalStepV2 p s = .done o) : WellFormedV2 p q := by
  have hReach : ∀ {s : State}, ReachesV2 p s₀ s → I s := by
    intro s h
    induction h with
    | refl => exact h0
    | tail _ hs ih =>
      exact match hs with
      | ⟨c, _, he⟩ => by
        induction hStep _ ih with
        | inl h1 =>
          exact match h1 with
          | ⟨s', h2, h3⟩ => by
            unfold evalStepV2Choice at he
            rw [h2] at he
            injection he with he
            subst he
            exact h3
        | inr h1 =>
          exact match h1 with
          | ⟨o, h2⟩ => by
            unfold evalStepV2Choice at he
            rw [h2] at he
            injection he
  refine ⟨⟨s₀, hInit, fun s _ => ⟨0, ?_⟩⟩, fun k hk => ?_⟩
  · unfold ValidChoiceV2
    cases isFmtWriteStrStepV2 p s with
    | true => exact .inl rfl
    | false => exact rfl
  · unfold ReachesResultV2 at hk
    rw [hInit] at hk
    exact match hk with
    | ⟨s, hs, c, _, he⟩ => by
      induction hStep s (hReach hs) with
      | inl h1 =>
        exact match h1 with
        | ⟨s', h2, _⟩ => by
          unfold evalStepV2Choice at he
          rw [h2] at he
          injection he
      | inr h1 =>
        exact match h1 with
        | ⟨o, h2⟩ => by
          unfold evalStepV2Choice at he
          rw [h2] at he
          injection he

/-- The checker supports the parameters of an entry point. -/
@[expose] noncomputable def entryOk (body : Body) : Bool :=
  !tyListHasRawPtrV2 (paramTys body) && !tyListHasDynV2 (paramTys body) &&
    if zips body then (paramTys body).all sliceParam
    else (paramTys body).all (paramOk true false) ||
      (paramTys body).all (paramOk false true) || oneOwner (paramTys body)

/-- The state in which an execution of `body` starts. -/
theorem initState_ok {p : Program} {q : Query} {body : Body}
    (hEntry : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hRaw : tyListHasRawPtrV2 (paramTys body) = false)
    (hDyn : tyListHasDynV2 (paramTys body) = false)
    (hValid : ValidEntryArgsV2 body q) :
    initStateV2 p q = .ok ⟨[⟨p.entryDefId, 0, 0,
      initLocalsLoop body q.args 0 body.locals, none, none, none⟩],
      q.callerMem, entryMemoryWithCaller q.callerMem⟩ := by
  exact match hValid with
  | ⟨hCM, hArgs, hRefs, hDisj, _⟩ => by
    unfold BodyStaticAdmittedV2 at hAdm
    have hRecVt := bool_and_right hAdm
    unfold programRecTysAndVTablesAdmittedV2 at hRecVt
    have hProgVt := bool_and_right hRecVt
    unfold programVTablesAdmittedV2 at hProgVt
    have hVt := bool_and_left (bool_and_left (bool_and_left
      (bool_and_left hProgVt)))
    have r11 := bool_and_left hAdm
    have hLocs := bool_and_right r11
    have r10 := bool_and_left (bool_and_left r11)
    have r8 := bool_and_left (bool_and_left (bool_and_left r10))
    have hAct := bool_and_right r8
    have r7 := bool_and_left r8
    have hCast := bool_and_right r7
    have r6 := bool_and_left r7
    have hDiscr := bool_and_right r6
    have r5 := bool_and_left r6
    have hSto := bool_and_right r5
    have r4 := bool_and_left r5
    have hArgLt := bool_and_right r4
    have r3 := bool_and_left r4
    have hCode := bool_not_true_eq_false (bool_and_right r3)
    have r1 := bool_and_left (bool_and_left r3)
    have hPV := bool_and_right r1
    have hPW := bool_and_left r1
    have hMem := entryMemory_eq (cm := q.callerMem) (args := q.args) hRaw
    unfold paramTys at hMem hDyn
    unfold initStateV2
    rw [hPW, hPV]
    dsimp only
    rw [hCM, hEntry]
    dsimp only
    rw [hCode, hArgLt, hSto, hDiscr, hCast, hAct, hLocs, hVt, hArgs, hDyn,
      hMem, hRefs]
    change (if !spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller q.callerMem)
      ((body.locals.drop 1).take body.argumentCount) q.args) then _
      else _) = _
    rw [hDisj]
    rfl

/-- An entry point starts in a state that satisfies the invariant. -/
theorem entry_inv {p : Program} {S : Certs} {body : Body} {C : Cert}
    {q : Query} {W : WriteSet} (hAll : acceptAll (envOf p) S = true)
    (hBody : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body)
    (hC : certOf S p.entryDefId = some C)
    (hWf : MemWf (entryMemoryWithCaller q.callerMem))
    (hW : ∀ aid i, W aid i →
      ∃ a, look (entryMemoryWithCaller q.callerMem) aid = some a)
    (hVals : ValsOk (entryMemoryWithCaller q.callerMem) W (paramTys body)
      q.args)
    (hZ : zips body = true → ApartArgs W (paramTys body) q.args) :
    Inv p S W ⟨[⟨p.entryDefId, 0, 0, initLocalsLoop body q.args 0 body.locals,
      none, none, none⟩], q.callerMem, entryMemoryWithCaller q.callerMem⟩ := by
  exact match acceptBody_inv (accept_of_certOf hAll hC) with
  | ⟨body', rty, hOk⟩ => by
    have hb := hOk.code
    change Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body'
      at hb
    rw [hBody] at hb
    injection hb with hb
    subst hb
    exact ⟨_, [], _, rty, rfl,
      Active.jump (frame := ⟨p.entryDefId, 0, 0,
        initLocalsLoop body q.args 0 body.locals, none, none, none⟩) rfl hC hOk
        (entry_frame hWf hW hVals hZ) hOk.entry, True.intro⟩

/-- An accepted body is safe for every valid argument. -/
theorem bodyVerified_of_accept {p : Program} {S : Certs} {d : DefId}
    {body : Body} {pre : Query → Prop}
    (hBody : Trusted.MirSemantics.getElem? p.bodies d = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hMem : (certOf S d).isSome = true) (hEntry : entryOk body = true)
    (hAll : acceptAll (envOf p) S = true) : BodyVerifiedV2 p d body pre := by
  refine ⟨hBody, hAdm, fun q hValid _ => ?_⟩
  cases hC : certOf S d with
  | none => rw [hC] at hMem; injection hMem
  | some C =>
    have hE := bool_and_left hEntry
    have hInit := initState_ok (p := entryProgForBody p d) (q := q) hBody
      hAdm (bool_not_true_eq_false (bool_and_left hE))
      (bool_not_true_eq_false (bool_and_right hE)) hValid
    have hWf := entryMemory_wf hValid.1
    have hRefs := hValid.2.2.1
    have hGo : ∀ W : WriteSet,
        (∀ aid i, W aid i →
          ∃ a, look (entryMemoryWithCaller q.callerMem) aid = some a) →
        ValsOk (entryMemoryWithCaller q.callerMem) W (paramTys body) q.args →
        (zips body = true → ApartArgs W (paramTys body) q.args) →
        WellFormedV2 (entryProgForBody p d) q := by
      intro W hW hVals hZ
      exact wellFormed_of_inv (I := Inv (entryProgForBody p d) S W) hInit
        (entry_inv (p := entryProgForBody p d) hAll hBody hC hWf hW hVals hZ)
        (fun s hs => inv_step (p := entryProgForBody p d) hAll hs)
    have hP := bool_and_right hEntry
    cases hz : zips body with
    | true =>
      rw [hz] at hP
      have hD : spansPairwiseDisjoint (valueAccessSpansList
          (entryMemoryWithCaller q.callerMem) (paramTys body) q.args) = true :=
        hValid.2.2.2.1
      have hS := sliceParams_ok hD hP hValid.2.1 hRefs (fun sp h => by
        rw [sliceParams_spans _ _ hP]
        exact h)
      exact hGo _ (fun _ _ h => h.1) hS.1 (fun _ => hS.2)
    | false =>
      rw [hz] at hP
      have hNo : ∀ {W : WriteSet}, zips body = true →
          ApartArgs W (paramTys body) q.args := fun h => by
        rw [hz] at h
        injection h
      induction (bool_or_eq_true_iff _ _).mp hP with
      | inr h =>
        exact match oneOwner_valsOk h hValid.2.1 hRefs with
        | ⟨W, hD, hVals⟩ => by exact hGo W hD hVals hNo
      | inl h =>
        induction (bool_or_eq_true_iff _ _).mp h with
        | inl h =>
          exact hGo (fun aid _ =>
              ∃ a, look (entryMemoryWithCaller q.callerMem) aid = some a)
            (fun _ _ h => h)
            (params_valOk ⟨fun _ aid a _ ha => ⟨a, ha⟩, fun h => by cases h⟩ h
              hValid.2.1 hRefs) hNo
        | inr h =>
          exact hGo (fun _ _ => False) (fun _ _ h => h.elim)
            (params_valOk ⟨fun h => (by injection h), fun _ _ _ h => h⟩ h
              hValid.2.1 hRefs) hNo

end Anneal.AutoV2
