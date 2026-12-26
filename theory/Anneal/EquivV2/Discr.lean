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
public import Anneal.AutoV2.Operand
public import Anneal.EquivV2.Args

public section

/-!
# Discriminants under a renaming of locals (`Anneal.EquivV2.Discr`)
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Exchange the slots and the memory in the result of a right-hand side. -/
@[expose] def relistV (ls : List LocalSlot) (m : MemoryState) : ValRes → ValRes
  | .ok (v, _, _) => .ok (v, ls, m)
  | .error k => .error k

section
variable (ls ρ : List LocalSlot) (m m' : MemoryState)

theorem discrEnum_relist (e : EnumTy) (o : Option Val) :
    evalDiscriminantOfVal e o ρ m' =
      relistV ρ m' (evalDiscriminantOfVal e o ls m) := by
  unfold evalDiscriminantOfVal
  cases !enumAdmitted e with
  | true => rfl
  | false =>
    cases e.tagRepr with
    | zeroSized =>
      cases o with
      | none =>
        dsimp only
        cases Trusted.MirSemantics.getElem? e.discriminants 0 <;> rfl
      | some v =>
        cases v with
        | enumVal e' i =>
          dsimp only
          cases EnumTy.beq e e' && Nat.beq i 0 with
          | false => rfl
          | true =>
            cases Trusted.MirSemantics.getElem? e.discriminants 0 <;> rfl
        | _ => rfl
    | scalar w s =>
      cases o with
      | none => rfl
      | some v =>
        cases v with
        | enumVal e' i =>
          dsimp only
          cases EnumTy.beq e e' && Nat.blt i e.discriminants.length with
          | false => rfl
          | true =>
            cases Trusted.MirSemantics.getElem? e.discriminants i <;> rfl
        | _ => rfl

theorem discrOrdering_relist (o : Option Val) :
    evalOrderingDiscriminantOfVal o ρ m' =
      relistV ρ m' (evalOrderingDiscriminantOfVal o ls m) := by
  unfold evalOrderingDiscriminantOfVal
  cases o with
  | none => rfl
  | some v => cases v <;> rfl

theorem discrOption_relist (o : Option Val) :
    evalOptionDiscriminantOfVal o ρ m' =
      relistV ρ m' (evalOptionDiscriminantOfVal o ls m) := by
  unfold evalOptionDiscriminantOfVal
  cases o with
  | none => rfl
  | some v => cases v <;> rfl

theorem discrAdt_relist (l : AdtEnumLayout) (d : MirTy) (o : Option Val) :
    evalAdtDiscriminantOfVal l d o ρ m' =
      relistV ρ m' (evalAdtDiscriminantOfVal l d o ls m) := by
  unfold evalAdtDiscriminantOfVal
  cases !MirTy.beq d (.int l.discrWidth l.discrSigned) with
  | true => rfl
  | false =>
    cases o with
    | none => rfl
    | some v =>
      cases v with
      | adtVal i w =>
        dsimp only
        cases Trusted.MirSemantics.getElem? l.discriminants i <;> rfl
      | _ => rfl

end

section
variable {r : Ren} {tys τ : List MirTy} {ls ρ : List LocalSlot}
  {m m' : MemoryState} {k n : LocalId} {d t : MirTy} {vt : List VTableDesc}

/-- The discriminant of the value `o` of type `t`. -/
@[expose] noncomputable def discrOf (d t : MirTy) (o : Option Val)
    (ls : List LocalSlot) (m : MemoryState) : ValRes :=
  match t with
  | .enum e =>
    if !MirTy.beq d (.int e.discrWidth e.discrSigned) then .error .unsupported
    else evalDiscriminantOfVal e o ls m
  | .ordering =>
    if !MirTy.beq d (.int .i8 true) then .error .unsupported
    else evalOrderingDiscriminantOfVal o ls m
  | .option _ =>
    if !MirTy.beq d (.int .isize true) then .error .unsupported
    else evalOptionDiscriminantOfVal o ls m
  | .adtEnum l _ | .recAdt _ (.adtEnum l _) =>
    evalAdtDiscriminantOfVal l d o ls m
  | _ => .error .unsupported

theorem discrOf_relist (ls ρ : List LocalSlot) (m m' : MemoryState)
    (d t : MirTy) (o : Option Val) :
    discrOf d t o ρ m' = relistV ρ m' (discrOf d t o ls m) := by
  unfold discrOf
  cases t with
  | enum e =>
    dsimp only
    cases !MirTy.beq d (.int e.discrWidth e.discrSigned) with
    | true => rfl
    | false => exact discrEnum_relist ls ρ m m' e o
  | ordering =>
    dsimp only
    cases !MirTy.beq d (.int .i8 true) with
    | true => rfl
    | false => exact discrOrdering_relist ls ρ m m' o
  | option inner =>
    dsimp only
    cases !MirTy.beq d (.int .isize true) with
    | true => rfl
    | false => exact discrOption_relist ls ρ m m' o
  | adtEnum l vs => exact discrAdt_relist ls ρ m m' l d o
  | recAdt i a =>
    cases a with
    | adtEnum l vs => exact discrAdt_relist ls ρ m m' l d o
    | _ => rfl
  | _ => rfl

theorem discr_relist {s : LocalSlot}
    (ht : Trusted.MirSemantics.getElem? tys k = some t)
    (hs : Trusted.MirSemantics.getElem? ls k = some s)
    (ht' : Trusted.MirSemantics.getElem? τ n = some t)
    (hs' : Trusted.MirSemantics.getElem? ρ n = some s)
    (hm : m' = m ∨ ∀ p, s ≠ .indirect p) :
    evalRvalueV2 τ ρ m' d (.discriminant ⟨n, []⟩) vt =
      relistV ρ m' (evalRvalueV2 tys ls m d (.discriminant ⟨k, []⟩) vt) := by
  unfold evalRvalueV2
  dsimp only
  rw [ht, hs, ht', hs']
  cases s with
  | dead => rfl
  | partialTuple fs => rfl
  | immediate o => exact discrOf_relist ls ρ m m' d t o
  | indirect mp =>
    exact match hm with
    | .inr h => absurd rfl (h mp)
    | .inl h => by
      subst h
      dsimp only
      cases layoutOfTyV2 t with
      | none => rfl
      | some lay =>
        dsimp only
        cases readMemDiscriminantV2 _ mp.allocId mp.offset lay.alignLog2 t d
          <;> rfl
  | movedEnumDiscr vi =>
    cases t with
    | option inner =>
      dsimp only
      cases (!MirTy.beq d (.int .isize true) ||
          !(Nat.beq vi 0 || Nat.beq vi 1)) <;> rfl
    | adtEnum l vs =>
      dsimp only
      cases MirTy.beq d (.int l.discrWidth l.discrSigned) with
      | false => rfl
      | true => cases Trusted.MirSemantics.getElem? l.discriminants vi <;> rfl
    | recAdt i a =>
      cases a with
      | adtEnum l vs =>
        dsimp only
        cases MirTy.beq d (.int l.discrWidth l.discrSigned) with
        | false => rfl
        | true => cases Trusted.MirSemantics.getElem? l.discriminants vi <;> rfl
      | _ => rfl
    | _ => rfl

/-- The discriminant of a local. -/
theorem discr_rn (hS : Sees r tys ls τ ρ) (hn : r.name k = some n)
    (hm : m' = m ∨ r.imm k = true) {v : Val} {ls1 : List LocalSlot}
    {m1 : MemoryState}
    (he : evalRvalueV2 tys ls m d (.discriminant ⟨k, []⟩) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved [] ls ls1 ∧
      evalRvalueV2 τ ρ m' d (.discriminant ⟨n, []⟩) vt = .ok (v, ρ, m') := by
  cases ht : Trusted.MirSemantics.getElem? tys k with
  | none => unfold evalRvalueV2 at he; dsimp only at he; rw [ht] at he; cases he
  | some t =>
    cases hs : Trusted.MirSemantics.getElem? ls k with
    | none =>
      unfold evalRvalueV2 at he; dsimp only at he; rw [ht, hs] at he
      injection he
    | some s =>
      have hm' : m' = m ∨ ∀ p, s ≠ .indirect p := by
        induction hm with
        | inl h => exact .inl h
        | inr h =>
          exact .inr fun p hp => hS.imm h p (by rw [hs, hp])
      have hSelf := discr_relist (d := d) (vt := vt) (m := m) ht hs ht hs
        (.inl rfl)
      rw [he] at hSelf
      injection hSelf with hSelf
      injection hSelf with _ hSelf
      injection hSelf with h1 h2
      subst h1
      subst h2
      refine ⟨rfl, .none _, ?_⟩
      rw [discr_relist ht hs (hS.ty hn ht) (hS.slot hn hs) hm', he]
      rfl

theorem evalDiscr_via (tys : List MirTy) (ls : List LocalSlot)
    (m : MemoryState) (k : LocalId) (ps : List ProjectionElem) :
    evalRvalueV2 tys ls m d (.discriminant ⟨k, .deref :: ps⟩) vt =
      match readPlaceV2 tys ls m false ⟨k, .deref :: ps⟩ with
      | .error k' =>
        match readProjMemDiscriminantV2 tys ls m d ⟨k, .deref :: ps⟩ with
        | .error k'' => .error k''
        | .ok (some v) => .ok (v, ls, m)
        | .ok none => .error k'
      | .ok (t, o, ls1, m1) =>
        match (match o with
            | some _ => Except.ok none
            | none => readProjMemDiscriminantV2 tys ls m d
                ⟨k, .deref :: ps⟩) with
        | .error k => .error k
        | .ok (some v) => .ok (v, ls, m)
        | .ok none => discrOf d t o ls1 m1 := by
  unfold evalRvalueV2
  rfl

theorem discrVia_relist {s : LocalSlot} {p : ProjectionElem}
    {ps : List ProjectionElem}
    (ht : Trusted.MirSemantics.getElem? tys k = some t)
    (hs : Trusted.MirSemantics.getElem? ls k = some s)
    (ht' : Trusted.MirSemantics.getElem? τ n = some t)
    (hs' : Trusted.MirSemantics.getElem? ρ n = some s)
    (hF : AutoV2.allFields (p :: ps) = true) :
    evalRvalueV2 τ ρ m d (.discriminant ⟨n, .deref :: p :: ps⟩) vt =
      relistV ρ m
        (evalRvalueV2 tys ls m d (.discriminant ⟨k, .deref :: p :: ps⟩) vt) := by
  have hRes : ∀ (tys : List MirTy) (ls : List LocalSlot),
      resolveIndexProjsV2 tys ls m (p :: ps) = .ok (p :: ps) :=
    fun _ _ => AutoV2.resolve_allFields _ hF
  have hTag : readProjMemDiscriminantV2 τ ρ m d ⟨n, .deref :: p :: ps⟩ =
      readProjMemDiscriminantV2 tys ls m d ⟨k, .deref :: p :: ps⟩ := by
    have hDeref : ∀ (tys : List MirTy) (ls : List LocalSlot),
        resolveIndexProjsV2 tys ls m (.deref :: p :: ps) =
          .ok (.deref :: p :: ps) := fun tys ls => by
      change consResolvedProjV2 .deref
        (resolveIndexProjsV2 tys ls m (p :: ps)) = _
      rw [hRes]
      rfl
    unfold readProjMemDiscriminantV2
    dsimp only
    rw [ht, hs, ht', hs', hDeref, hDeref]
  rw [evalDiscr_via, evalDiscr_via, readPlace_via ht hs ht' hs' rfl
    (hRes tys ls) (hRes τ ρ), hTag]
  cases readPlaceV2 tys ls m false ⟨k, .deref :: p :: ps⟩ with
  | error e =>
    change (match readProjMemDiscriminantV2 tys ls m d _ with
      | .error k'' => Except.error k''
      | .ok (some v) => Except.ok (v, ρ, m)
      | .ok none => Except.error e) = _
    cases readProjMemDiscriminantV2 tys ls m d ⟨k, .deref :: p :: ps⟩ with
    | error _ => rfl
    | ok o => cases o <;> rfl
  | ok q =>
    exact match q with
    | (t', o, ls1, m1) => by
      cases o with
      | some v => exact discrOf_relist ls1 ρ m1 m d t' (some v)
      | none =>
        change (match readProjMemDiscriminantV2 tys ls m d _ with
          | .error k => Except.error k
          | .ok (some v) => Except.ok (v, ρ, m)
          | .ok none => discrOf d t' none ρ m) = relistV ρ m
            (match readProjMemDiscriminantV2 tys ls m d _ with
            | .error k => Except.error k
            | .ok (some v) => Except.ok (v, ls, m)
            | .ok none => discrOf d t' none ls1 m1)
        cases readProjMemDiscriminantV2 tys ls m d ⟨k, .deref :: p :: ps⟩ with
        | error _ => rfl
        | ok o =>
          cases o with
          | some v => rfl
          | none => exact discrOf_relist ls1 ρ m1 m d t' none

/-- The discriminant of an enum behind a pointer. -/
theorem discrVia_rn (hS : Sees r tys ls τ ρ) (hn : r.name k = some n)
    {p : ProjectionElem} {ps : List ProjectionElem}
    (hF : AutoV2.allFields (p :: ps) = true) {v : Val} {ls1 : List LocalSlot}
    {m1 : MemoryState}
    (he : evalRvalueV2 tys ls m d (.discriminant ⟨k, .deref :: p :: ps⟩) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved [] ls ls1 ∧
      evalRvalueV2 τ ρ m d (.discriminant ⟨n, .deref :: p :: ps⟩) vt =
        .ok (v, ρ, m) := by
  cases ht : Trusted.MirSemantics.getElem? tys k with
  | none =>
    rw [evalDiscr_via] at he
    unfold readPlaceV2 readProjMemDiscriminantV2 at he
    dsimp only at he
    rw [ht] at he
    cases he
  | some t =>
    cases hs : Trusted.MirSemantics.getElem? ls k with
    | none =>
      rw [evalDiscr_via] at he
      unfold readPlaceV2 readProjMemDiscriminantV2 at he
      dsimp only at he
      rw [ht, hs] at he
      cases he
    | some s =>
      have hSelf := discrVia_relist (d := d) (vt := vt) (m := m) ht hs ht hs hF
      rw [he] at hSelf
      injection hSelf with hSelf
      injection hSelf with _ hSelf
      injection hSelf with h1 h2
      subst h1
      subst h2
      refine ⟨rfl, .none _, ?_⟩
      rw [discrVia_relist ht hs (hS.ty hn ht) (hS.slot hn hs) hF, he]
      rfl

end

end Anneal.EquivV2
