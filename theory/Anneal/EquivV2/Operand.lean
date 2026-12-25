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
public import Anneal.AutoV2.Lists
public import Anneal.EquivV2.Rename

public section

/-!
# Operands under a renaming of locals (`Anneal.EquivV2.Operand`)

The list of slots that a body is compared in never changes when an operand is
read, so a move in the body corresponds to a copy there.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- `ls1` is the frame `ls` after the values of the locals `js` were moved
out. -/
structure Moved (js : List LocalId) (ls ls1 : List LocalSlot) : Prop where
  len : ls1.length = ls.length
  out : ∀ {k : LocalId}, isIn k js = true →
    Trusted.MirSemantics.getElem? ls1 k = some (.immediate none)
  same : ∀ {k : LocalId}, isIn k js = false →
    Trusted.MirSemantics.getElem? ls1 k = Trusted.MirSemantics.getElem? ls k

theorem Moved.none (ls : List LocalSlot) : Moved [] ls ls :=
  ⟨rfl, fun h => (by injection h), fun _ => rfl⟩

theorem isIn_cons (k j : LocalId) (js : List LocalId) :
    isIn k (j :: js) =
      match Nat.beq k j with
      | true => true
      | false => isIn k js := rfl

theorem isIn_append (k : LocalId) : ∀ (as bs : List LocalId),
    isIn k (as ++ bs) = match isIn k as with | true => true | false => isIn k bs
  | [], _ => rfl
  | a :: as, bs => by
    have ih := isIn_append k as bs
    change isIn k (a :: (as ++ bs)) = _
    rw [isIn_cons, isIn_cons]
    induction Nat.beq k a with
    | true => rfl
    | false => exact ih

theorem Moved.trans {js js' : List LocalId} {ls ls1 ls2 : List LocalSlot}
    (h : Moved js ls ls1) (h' : Moved js' ls1 ls2) :
    Moved (js ++ js') ls ls2 where
  len := h'.len.trans h.len
  out {k} hk := by
    rw [isIn_append] at hk
    induction hk' : isIn k js' with
    | true => exact h'.out hk'
    | false =>
      rw [h'.same hk']
      induction hj : isIn k js with
      | true => exact h.out hj
      | false => rw [hj, hk'] at hk; injection hk
  same {k} hk := by
    rw [isIn_append] at hk
    induction hj : isIn k js with
    | true => rw [hj] at hk; injection hk
    | false =>
      rw [hj] at hk
      exact (h'.same hk).trans (h.same hj)

theorem Sees.drop {r : Ren} {tys τ : List MirTy} {ls ls1 ρ : List LocalSlot}
    {js : List LocalId} (h : Sees r tys ls τ ρ) (hM : Moved js ls ls1) :
    Sees (r.drop js) tys ls1 τ ρ where
  ty {k n t} hn ht := by
    unfold Ren.drop at hn
    dsimp only at hn
    induction hk : isIn k js with
    | true => rw [hk] at hn; injection hn
    | false => rw [hk] at hn; exact h.ty hn ht
  slot {k n s} hn hs := by
    unfold Ren.drop at hn
    dsimp only at hn
    induction hk : isIn k js with
    | true => rw [hk] at hn; injection hn
    | false =>
      rw [hk] at hn
      rw [hM.same hk] at hs
      exact h.slot hn hs
  tyOf ht := h.tyOf ht
  imm {k} hi := by
    unfold Ren.drop at hi
    dsimp only at hi
    induction hk : isIn k js with
    | true => rw [hk] at hi; injection hi
    | false =>
      rw [hk] at hi
      rw [hM.same hk]
      exact h.imm hi
  move {k} hv := by
    unfold Ren.drop at hv
    unfold Ren.drop
    dsimp only at hv
    dsimp only
    induction hk : isIn k js with
    | true => rw [hk] at hv; injection hv
    | false => rw [hk] at hv; exact h.move hv
  mem {k} hi := by
    unfold Ren.drop at hi
    dsimp only at hi
    induction hk : isIn k js with
    | true => rw [hk] at hi; injection hi
    | false =>
      rw [hk] at hi
      rw [hM.same hk]
      exact h.mem hi

/-- Constants that the comparison supports. A reference to a constant in memory
allocates it, so it is not one of them. -/
@[expose] def constOk (c : ConstOperand) : Bool :=
  match c.lit with
  | .scalar _ =>
    match c.ty with
    | .int _ _ | .bool | .char => true
    | _ => false
  | .zeroSized =>
    match c.ty with
    | .unit | .fnDef _ | .struct_ _ _ => true
    | _ => false
  | .rodataBytes _ => true
  | _ => false

/-- Rename an operand, and list the local it moves. -/
@[expose] def rnOperand (r : Ren) : Operand → Option (Operand × List LocalId)
  | .constant c =>
    match constOk c with
    | true => some (.constant c, [])
    | false => none
  | .copy pl =>
    match rnPlace r pl with
    | some pl' => some (.copy pl', [])
    | none => none
  | .move pl =>
    match pl.projection, r.mayMove pl.localId, r.name pl.localId with
    | [], true, some n => some (.copy ⟨n, []⟩, [pl.localId])
    | _, _, _ => none

/-- Operands whose value does not depend on memory. -/
@[expose] def stableOperand (r : Ren) : Operand → Bool
  | .constant _ => true
  | .copy pl | .move pl => pl.projection.isEmpty && r.imm pl.localId

/-- The type of an operand, if it is known. -/
@[expose] def operandTy (r : Ren) : Operand → Option MirTy
  | .constant c => some c.ty
  | .copy pl | .move pl =>
    match pl.projection with
    | [] => r.tyOf pl.localId
    | _ => none

theorem const_relist (tys τ : List MirTy) (ls ρ : List LocalSlot)
    (m m' : MemoryState) {c : ConstOperand} (h : constOk c = true) :
    evalOperandToSlotV2 τ ρ m' (.constant c) =
      relist ρ m' (evalOperandToSlotV2 tys ls m (.constant c)) := by
  change Maps _ _ _
  exact match c with
  | ⟨ty, lit⟩ => by
    induction lit with
    | scalar bits =>
      cases ty with
      | int _ _ | bool | char => exact .exc (fun _ => rfl) fun _ => rfl
      | _ => injection h
    | zeroSized =>
      cases ty with
      | unit | fnDef _ => exact .refl
      | struct_ _ _ => exact .excOpt (fun _ => rfl) rfl fun _ => rfl
      | _ => injection h
    | rodataBytes bs =>
      exact .ite rfl (.excOpt (fun _ => rfl) rfl fun _ => rfl)
    | _ => injection h

theorem readPlace_imm {tys : List MirTy} {ls : List LocalSlot}
    (m : MemoryState) {k : LocalId} {o : Option Val} (b : Bool)
    (hs : Trusted.MirSemantics.getElem? ls k = some (.immediate o)) :
    readPlaceV2 tys ls m b ⟨k, []⟩ =
      match Trusted.MirSemantics.getElem? tys k with
      | none => .error .unsupported
      | some t =>
        if !isSupportedV2LocalTy t then .error .unsupported
        else if b then
          match Trusted.MirSemantics.setElem? ls k (liveUninitSlot t) with
          | some ls1 => .ok (t, o, ls1, m)
          | none => .error .unsupported
        else .ok (t, o, ls, m) := by
  unfold readPlaceV2
  dsimp only
  rw [hs]
  induction Trusted.MirSemantics.getElem? tys k with
  | none => rfl
  | some t =>
    dsimp only
    induction !isSupportedV2LocalTy t with
    | true => rfl
    | false =>
      induction b with
      | false => rfl
      | true =>
        induction Trusted.MirSemantics.setElem? ls k (liveUninitSlot t) <;> rfl

/-- A local that is not in memory has a slot for a value if it can be read. -/
theorem read_open {tys : List MirTy} {ls : List LocalSlot} {m : MemoryState}
    {k : LocalId} {b : Bool} {q : MirTy × Option Val × List LocalSlot ×
      MemoryState}
    (hN : ∀ p : MemPlace,
      Trusted.MirSemantics.getElem? ls k ≠ some (.indirect p))
    (h : readPlaceV2 tys ls m b ⟨k, []⟩ = .ok q) :
    ∃ o, Trusted.MirSemantics.getElem? ls k = some (.immediate o) := by
  unfold readPlaceV2 at h
  dsimp only at h
  induction ht : Trusted.MirSemantics.getElem? tys k with
  | none => rw [ht] at h; injection h
  | some t =>
    induction hs : Trusted.MirSemantics.getElem? ls k with
    | none => rw [ht, hs] at h; injection h
    | some s =>
      rw [ht, hs] at h
      induction s with
      | immediate o => exact ⟨o, rfl⟩
      | indirect p => exact absurd hs (hN p)
      | dead => injection h
      | _ =>
        dsimp only at h
        induction hU : !isSupportedV2LocalTy t with
        | true => rw [hU] at h; injection h
        | false => rw [hU] at h; injection h

theorem moved_one {ls ls1 : List LocalSlot} {k : LocalId}
    (h : Trusted.MirSemantics.setElem? ls k (.immediate none) = some ls1) :
    Moved [k] ls ls1 := by
  have hs := AutoV2.setElem?_some h
  refine ⟨hs.2.2, fun {j} hj => ?_, fun {j} hj => ?_⟩
  · rw [isIn_cons] at hj
    induction hb : Nat.beq j k with
    | true => rw [nat_eq_of_beq hb]; exact hs.1
    | false => rw [hb] at hj; injection hj
  · rw [isIn_cons] at hj
    induction hb : Nat.beq j k with
    | true => rw [hb] at hj; injection hj
    | false =>
      refine hs.2.1 j (fun he => ?_)
      subst he
      rw [nat_beq_refl] at hb
      injection hb

section
variable {r : Ren} {tys τ : List MirTy} {ls ρ : List LocalSlot}
  {m m' : MemoryState}

theorem operand_rn (hS : Sees r tys ls τ ρ) {op op' : Operand}
    {js : List LocalId} {t : MirTy} {o : Option Val} {ls1 : List LocalSlot}
    {m1 : MemoryState} (h : rnOperand r op = some (op', js))
    (hm : m' = m ∨ stableOperand r op = true)
    (he : evalOperandToSlotV2 tys ls m op = .ok (t, o, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalOperandToSlotV2 τ ρ m' op' = .ok (t, o, ρ, m') := by
  induction op with
  | constant c =>
    unfold rnOperand at h
    dsimp only at h
    induction hc : constOk c with
    | false => rw [hc] at h; injection h
    | true =>
      rw [hc] at h
      injection h with h
      injection h with h1 h2
      subst h1
      subst h2
      have hSelf := const_relist tys tys ls ls m m hc
      rw [he] at hSelf
      injection hSelf with hSelf
      injection hSelf with _ hSelf
      injection hSelf with _ hSelf
      injection hSelf with hl hm1
      subst hl
      subst hm1
      refine ⟨rfl, .none _, ?_⟩
      rw [const_relist tys τ _ ρ _ m' hc, he]
      rfl
  | copy pl =>
    unfold rnOperand at h
    dsimp only at h
    induction hp : rnPlace r pl with
    | none => rw [hp] at h; injection h
    | some pl' =>
      rw [hp] at h
      injection h with h
      injection h with h1 h2
      subst h1
      subst h2
      have he' : readPlaceV2 tys ls m false pl = .ok (t, o, ls1, m1) := he
      induction hm with
      | inl hm =>
        subst hm
        have hSelf := readPlace_rn
          (r := .self (fun _ => none) (fun _ => false) fun _ => false)
          (Sees.self (fun h => by injection h) (fun h => by injection h)
            fun h => by injection h)
          (rnPlace_self hp).1 he'
        rw [he'] at hSelf
        injection hSelf with hSelf
        injection hSelf with _ hSelf
        injection hSelf with _ hSelf
        injection hSelf with hl hm1
        subst hl
        subst hm1
        refine ⟨rfl, .none _, ?_⟩
        change readPlaceV2 τ ρ _ false pl' = _
        rw [readPlace_rn hS hp he', he']
        rfl
      | inr hm =>
        exact match pl, rnPlace_inv hp with
        | ⟨k, ps⟩, ⟨n, qs, hpl, hn, hq⟩ => by
          subst hpl
          cases ps with
          | cons p ps => injection hm
          | nil =>
            injection hq with hq
            subst hq
            exact match read_open (hS.imm hm) he' with
            | ⟨v, hs⟩ => by
              rw [readPlace_imm m false hs] at he'
              induction ht : Trusted.MirSemantics.getElem? tys k with
              | none => rw [ht] at he'; injection he'
              | some t' =>
                rw [ht] at he'
                dsimp only at he'
                induction hU : !isSupportedV2LocalTy t' with
                | true => rw [hU] at he'; injection he'
                | false =>
                  rw [hU] at he'
                  injection he' with he'
                  injection he' with h1 h2
                  injection h2 with h2 h3
                  injection h3 with h3 h4
                  subst h1
                  subst h2
                  subst h3
                  subst h4
                  refine ⟨rfl, .none _, ?_⟩
                  change readPlaceV2 τ ρ m' false ⟨n, []⟩ = _
                  rw [readPlace_imm m' false (hS.slot hn hs), hS.ty hn ht]
                  dsimp only
                  rw [hU]
                  rfl
  | move pl =>
    exact match pl with
    | ⟨k, ps⟩ => by
      unfold rnOperand at h
      dsimp only at h
      cases ps with
      | cons p ps => injection h
      | nil =>
        induction hv : r.mayMove k with
        | false => rw [hv] at h; injection h
        | true =>
          induction hn : r.name k with
          | none => rw [hv, hn] at h; injection h
          | some n =>
            rw [hv, hn] at h
            injection h with h
            injection h with h1 h2
            subst h1
            subst h2
            exact match hS.move hv with
            | ⟨hi, t', ht, hu⟩ => by
              have he' : readPlaceV2 tys ls m true ⟨k, []⟩ =
                .ok (t, o, ls1, m1) := he
              exact match read_open (hS.imm hi) he' with
              | ⟨v, hs⟩ => by
                rw [readPlace_imm m true hs, ht] at he'
                dsimp only at he'
                induction hU : !isSupportedV2LocalTy t' with
                | true => rw [hU] at he'; injection he'
                | false =>
                  rw [hU, hu] at he'
                  induction hSet : Trusted.MirSemantics.setElem? ls k
                      (.immediate none) with
                  | none => rw [hSet] at he'; injection he'
                  | some l =>
                    rw [hSet] at he'
                    injection he' with he'
                    injection he' with h1 h2
                    injection h2 with h2 h3
                    injection h3 with h3 h4
                    subst h1
                    subst h2
                    subst h3
                    subst h4
                    refine ⟨rfl, moved_one hSet, ?_⟩
                    change readPlaceV2 τ ρ m' false ⟨n, []⟩ = _
                    rw [readPlace_imm m' false (hS.slot hn hs), hS.ty hn ht]
                    dsimp only
                    rw [hU]
                    rfl
theorem const_ty (tys : List MirTy) (ls : List LocalSlot) (m : MemoryState)
    {c : ConstOperand} (h : constOk c = true) {t : MirTy} {o : Option Val}
    {ls1 : List LocalSlot} {m1 : MemoryState}
    (he : evalOperandToSlotV2 tys ls m (.constant c) = .ok (t, o, ls1, m1)) :
    t = c.ty := by
  have hOk : ∀ {t' : MirTy} {o' : Option Val} {l : List LocalSlot},
      (.ok (t', o', l, m) : Except FaultKind (MirTy × Option Val ×
        List LocalSlot × MemoryState)) = .ok (t, o, ls1, m1) → t = t' := by
    intro t' o' l h
    injection h with h
    injection h with h _
    exact h.symm
  exact match c with
  | ⟨ty, lit⟩ => by
    revert he
    unfold evalOperandToSlotV2
    dsimp only
    induction lit with
    | scalar bits =>
      cases ty with
      | int w s =>
        dsimp only
        induction evalConstLit (.int w s) (.scalar bits) with
        | error k => exact fun he => (by injection he)
        | ok v => exact hOk
      | bool =>
        dsimp only
        induction evalConstLit .bool (.scalar bits) with
        | error k => exact fun he => (by injection he)
        | ok v => exact hOk
      | char =>
        dsimp only
        induction evalConstLit .char (.scalar bits) with
        | error k => exact fun he => (by injection he)
        | ok v => exact hOk
      | _ => injection h
    | zeroSized =>
      cases ty with
      | unit =>
        dsimp only
        induction evalConstLit .unit .zeroSized with
        | error k => exact fun he => (by injection he)
        | ok v => exact hOk
      | fnDef d =>
        dsimp only
        induction evalConstLitV2 (.fnDef d) .zeroSized with
        | error k => exact fun he => (by injection he)
        | ok v => exact hOk
      | struct_ l fs =>
        dsimp only
        induction decodeValV2 profileV2TargetEndian (.struct_ l fs) [] with
        | error k => exact fun he => (by injection he)
        | ok o =>
          induction o with
          | none => exact fun he => (by injection he)
          | some v => exact hOk
      | _ => injection h
    | rodataBytes bs =>
      dsimp only
      induction (!isSupportedV2DataTy ty &&
          !rodataAdtVariantDataOkV2 ty (bs.map rodataByteToAllocByte)) with
      | true => exact fun he => (by injection he)
      | false =>
        induction decodeValV2 profileV2TargetEndian ty
            (bs.map rodataByteToAllocByte) with
        | error k => exact fun he => (by injection he)
        | ok o =>
          induction o with
          | none => exact fun he => (by injection he)
          | some v => exact hOk
    | _ => injection h

theorem operand_ty (hS : Sees r tys ls τ ρ) {op op' : Operand}
    {js : List LocalId} {t t' : MirTy} {o : Option Val} {ls1 : List LocalSlot}
    {m1 : MemoryState} (h : rnOperand r op = some (op', js))
    (hT : operandTy r op = some t')
    (he : evalOperandToSlotV2 tys ls m op = .ok (t, o, ls1, m1)) :
    t = t' := by
  have hPl : ∀ (b : Bool) {pl : Place}, operandTy r (.copy pl) = some t' →
      readPlaceV2 tys ls m b pl = .ok (t, o, ls1, m1) → t = t' := by
    intro b pl hT he
    exact match pl with
    | ⟨k, ps⟩ => by
      cases ps with
      | cons p ps => injection hT
      | nil =>
        have hk := hS.tyOf hT
        unfold readPlaceV2 at he
        dsimp only at he
        rw [hk] at he
        have hOk : ∀ {o' : Option Val} {l : List LocalSlot} {mm},
            (.ok (t', o', l, mm) : Except FaultKind (MirTy × Option Val ×
              List LocalSlot × MemoryState)) = .ok (t, o, ls1, m1) →
              t = t' := by
          intro o' l mm h
          injection h with h
          injection h with h _
          exact h.symm
        induction hs : Trusted.MirSemantics.getElem? ls k with
        | none => rw [hs] at he; injection he
        | some s =>
          rw [hs] at he
          induction s with
          | dead => injection he
          | immediate o' =>
            dsimp only at he
            induction hU : !isSupportedV2LocalTy t' with
            | true => rw [hU] at he; injection he
            | false =>
              rw [hU] at he
              induction b with
              | false => exact hOk he
              | true =>
                induction hSet : Trusted.MirSemantics.setElem? ls k
                    (liveUninitSlot t') with
                | none => rw [hSet] at he; injection he
                | some l => rw [hSet] at he; exact hOk he
          | indirect mp =>
            dsimp only at he
            induction hU : !isSupportedV2LocalTy t' with
            | true => rw [hU] at he; injection he
            | false =>
              rw [hU] at he
              induction hL : loadIndirectV2 m t' mp with
              | error k => rw [hL] at he; injection he
              | ok o' =>
                rw [hL] at he
                induction b with
                | false => exact hOk he
                | true =>
                  induction hD : deinitIndirectV2 m t' mp with
                  | error k => rw [hD] at he; injection he
                  | ok mm => rw [hD] at he; exact hOk he
          | _ =>
            dsimp only at he
            induction hU : !isSupportedV2LocalTy t' with
            | true => rw [hU] at he; injection he
            | false => rw [hU] at he; injection he
  induction op with
  | constant c =>
    unfold rnOperand at h
    dsimp only at h
    induction hc : constOk c with
    | false => rw [hc] at h; injection h
    | true =>
      injection hT with hT
      rw [const_ty tys ls m hc he]
      exact hT
  | copy pl => exact hPl false hT he
  | move pl => exact hPl true hT he

end

end Anneal.EquivV2
