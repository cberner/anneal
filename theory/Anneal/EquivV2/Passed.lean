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
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Entry
public import Anneal.EquivV2.Args
public import Anneal.EquivV2.Calls
public import Anneal.EquivV2.Enter
public import Anneal.EquivV2.Normal

public section

/-!
# The arguments of a call that one side makes (`Anneal.EquivV2.Passed`)

`enterAlone` gives every argument an entry of the table, and describes the
locals of the called body on entry.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Whether the value of an operand of the table does not depend on memory. -/
@[expose] def fixedArg : Operand → Bool
  | .constant _ => true
  | _ => false

/-- The operands `as` read the values `vs` from the entries, and still do when
the table grows. -/
@[expose] def ReadsAll (m : MemoryState) (τ : List MirTy)
    (ρ : List LocalSlot) : List Operand → List (MirTy × Val) → Prop
  | [], [] => True
  | a :: as, (t, v) :: vs =>
    (∀ (τ' : List MirTy) (ρ' : List LocalSlot) (m' : MemoryState),
      Grows τ τ' → Grows ρ ρ' → (m' = m ∨ fixedArg a = true) →
        evalOperandToSlotV2 τ' ρ' m' a = .ok (t, some v, ρ', m')) ∧
      ReadsAll m τ ρ as vs
  | _, _ => False

/-- The entries of the values that the operands `as` read, which have the types
`tys`. -/
@[expose] noncomputable def argsAt : List MirTy → List Operand → List Entry →
    Option (List Entry × List Nat)
  | [], [], es => some (es, [])
  | t :: tys, a :: as, es =>
    match argsAt tys as (valueEntry es t (.use a) (fixedArg a)).1 with
    | some (es', ns) =>
      some (es', (valueEntry es t (.use a) (fixedArg a)).2 :: ns)
    | none => none
  | [], _ :: _, _ | _ :: _, [], _ => none

/-- The locals of the body `callee` on entry, if it is called with the arguments
`as`. -/
@[expose] noncomputable def enterAlone (es : List Entry) (callee : Body)
    (as : List Operand) : Option (List Entry × List Loc) :=
  match argsAt (AutoV2.paramTys callee) as es with
  | some (es', ns) =>
    entryLocs callee
      (fun i => match nth ns i with | some n => .at n | none => .any)
      callee.locals 0 es'
  | none => none

section
variable {vt : List VTableDesc} {m : MemoryState} {τ τ' : List MirTy}
  {ρ ρ' : List LocalSlot} {tys : List MirTy}

theorem ReadsAll.grow (hT : Grows τ τ') (hR : Grows ρ ρ') :
    ∀ {as : List Operand} {vs : List (MirTy × Val)},
      ReadsAll m τ ρ as vs → ReadsAll m τ' ρ' as vs
  | [], [], _ => trivial
  | _ :: _, (_, _) :: _, h =>
    ⟨fun τ₂ ρ₂ m' h1 h2 h3 => h.1 τ₂ ρ₂ m' (hT.trans h1) (hR.trans h2) h3,
      h.2.grow hT hR⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem fixed_stable {r : Ren} {op a : Operand} {js : List LocalId}
    (h : rnOperand r op = some (a, js)) (ha : fixedArg a = true) :
    stableOperand r op = true := by
  cases op with
  | constant c => rfl
  | copy pl =>
    unfold rnOperand at h
    dsimp only at h
    cases hp : rnPlace r pl with
    | none => rw [hp] at h; injection h
    | some pl' =>
      rw [hp] at h
      injection h with h
      injection h with h _
      subst h
      injection ha
  | move pl =>
    unfold rnOperand at h
    dsimp only at h
    cases hp : pl.projection with
    | cons _ _ => rw [hp] at h; injection h
    | nil =>
      cases hv : r.mayMove pl.localId with
      | false => rw [hp, hv] at h; injection h
      | true =>
        cases hn : r.name pl.localId with
        | none => rw [hp, hv, hn] at h; injection h
        | some n =>
          rw [hp, hv, hn] at h
          injection h with h
          injection h with h _
          subst h
          injection ha

/-- Every renamed argument reads its value from the table. -/
theorem args_reads : ∀ {ops as : List Operand} {r : Ren}
    {ls ls1 : List LocalSlot} {js : List LocalId} {vs : List (MirTy × Val)}
    {m1 : MemoryState}, (∀ {τ' : List MirTy} {ρ' : List LocalSlot},
      Grows τ τ' → Grows ρ ρ' → Sees r tys ls τ' ρ') →
    rnArgs r ops = some (as, js) →
    evalArgOperandsV2 tys ls m ops = .ok (vs, ls1, m1) → ReadsAll m τ ρ as vs
  | [], as, r, ls, ls1, js, vs, m1, _, h, he => by
    injection h with h
    injection h with h1 _
    subst h1
    injection he with he
    injection he with h1 _
    subst h1
    exact trivial
  | op :: ops, as, r, ls, ls1, js, vs, m1, hS, h, he => by
    exact match rnArgs_cons h with
    | ⟨a, js1, as1, js2, h1, h2, h3, _⟩ => by
      subst h3
      unfold evalArgOperandsV2 at he
      cases hO : evalOperandToSlotV2 tys ls m op with
      | error k => rw [hO] at he; injection he
      | ok q =>
        exact match q, hO with
        | (t, o, l, mm), hO => by
          rw [hO] at he
          cases o with
          | none => injection he
          | some v =>
            dsimp only at he
            have hr := operand_rn (hS (Grows.refl _) (Grows.refl _)) h1
              (.inl rfl) hO
            rw [hr.1] at he
            cases hT : evalArgOperandsV2 tys l m ops with
            | error k => rw [hT] at he; injection he
            | ok q2 =>
              exact match q2, hT with
              | (vs', l2, m2), hT => by
                rw [hT] at he
                injection he with he
                injection he with h5 _
                subst h5
                refine ⟨fun τ' ρ' m' h6 h7 h8 => ?_, args_reads
                  (fun h6 h7 => (hS h6 h7).drop hr.2.1) h2 hT⟩
                refine (operand_rn (hS h6 h7) h1 ?_ hO).2.2
                exact match h8 with
                | .inl h8 => .inl h8
                | .inr h8 => .inr (fixed_stable h1 h8)

/-- What `argsAt` says about the arguments is true. -/
theorem argsAt_ok : ∀ {tys : List MirTy} {as : List Operand}
    {es es' : List Entry} {ρ : List LocalSlot} {vs : List (MirTy × Val)}
    {ns : List Nat}, argsAt tys as es = some (es', ns) → TableOk vt m es ρ →
    ReadsAll m (tysOf es) ρ as vs → typedArgsMatchV2 vs tys = true →
    checkArgsMatchV2 (argValues vs) tys = true →
    ∃ ρ', TableOk vt m es' ρ' ∧ Grows (tysOf es) (tysOf es') ∧ Grows ρ ρ' ∧
      ∀ {i : Nat} {t : MirTy}, Trusted.MirSemantics.getElem? tys i = some t →
        ∃ n v, Trusted.MirSemantics.getElem? ns i = some n ∧
          Trusted.MirSemantics.getElem? (tysOf es') n = some t ∧
          Trusted.MirSemantics.getElem? (argValues vs) i = some v ∧
          Trusted.MirSemantics.getElem? ρ' n = some (.immediate (some v))
  | [], [], es, es', ρ, vs, ns, h, hT, _, _, _ => by
    injection h with h
    injection h with h1 h2
    subst h1
    subst h2
    exact ⟨ρ, hT, Grows.refl _, Grows.refl _, fun h => by injection h⟩
  | [], _ :: _, _, _, _, _, _, h, _, _, _, _ => by injection h
  | _ :: _, [], _, _, _, _, _, h, _, _, _, _ => by injection h
  | t :: tys, a :: as, es, es', ρ, [], ns, _, _, hR, _, _ => hR.elim
  | t :: tys, a :: as, es, es', ρ, (t', v) :: vs, ns, h, hT, hR, hTy, hV => by
    have ht := AutoV2.mirTy_beq_sound _ _
      (show MirTy.beq t' t = true from bool_and_left hTy)
    subst ht
    have hv : checkValV2 v t' = true := bool_and_left hV
    have hC : Computes vt m (tysOf es) ρ t' (.use a) (fixedArg a) v := by
      intro τ' ρ' m' h1 h2 h3
      unfold evalRvalueV2
      dsimp only
      rw [hR.1 τ' ρ' m' h1 h2 h3]
      dsimp only
      rw [AutoV2.mirTy_beq_refl]
      rfl
    unfold argsAt at h
    cases hq : argsAt tys as (valueEntry es t' (.use a) (fixedArg a)).1 with
    | none => rw [hq] at h; injection h
    | some q =>
      exact match q, hq with
      | (es₂, ns'), hq => by
        rw [hq] at h
        injection h with h
        injection h with h1 h2
        subst h1
        subst h2
        exact match valueEntry_ok hT hC hv with
        | ⟨ρ₁, hA⟩ => by
          exact match argsAt_ok hq hA.ok (hR.2.grow hA.tys hA.slots)
              (bool_and_right hTy) (bool_and_right hV) with
          | ⟨ρ₂, h3, h4, h5, h6⟩ => by
            refine ⟨ρ₂, h3, Grows.trans hA.tys h4, Grows.trans hA.slots h5,
              fun {i t} hi => ?_⟩
            cases i with
            | zero =>
              injection hi with hi
              subst hi
              exact ⟨_, v, rfl, h4 hA.ty, rfl, h5 hA.slot⟩
            | succ i => exact h6 (i := i) hi

/-- What `enterAlone` says about the called body is true. -/
theorem enterAlone_ok {callee : Body} {as : List Operand}
    {es es' : List Entry} {σ : List Loc}
    (h : enterAlone es callee as = some (es', σ)) (hT : TableOk vt m es ρ)
    {vs : List (MirTy × Val)} (hR : ReadsAll m (tysOf es) ρ as vs)
    (hTy : typedArgsMatchV2 vs (AutoV2.paramTys callee) = true)
    (hV : checkArgsMatchV2 (argValues vs) (AutoV2.paramTys callee) = true) :
    ∃ ρ', Next vt m callee.locals es ρ es' σ
      (initLocalsLoop callee (argValues vs) 0 callee.locals) ρ' := by
  unfold enterAlone at h
  cases hq : argsAt (AutoV2.paramTys callee) as es with
  | none => rw [hq] at h; injection h
  | some q =>
    exact match q, hq with
    | (es₁, ns), hq => by
      rw [hq] at h
      dsimp only at h
      exact match argsAt_ok hq hT hR hTy hV with
      | ⟨ρ₁, h1, h2, h3, h4⟩ => by
        exact match entryLocs_ok (fun j => by rw [Nat.zero_add]) h h1
            ⟨fun {i t} hi => match h4 hi with
              | ⟨n, v, h5, h6, h7, h8⟩ =>
                ⟨n, v, by rw [nth_eq, h5], h6, h7, h8⟩⟩ with
        | ⟨ρ₂, hN⟩ => ⟨ρ₂, hN.ok, hN.tracks, Grows.trans h2 hN.tys,
            Grows.trans h3 hN.slots⟩

end

end Anneal.EquivV2
