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
public import Anneal.EquivV2.Args

public section

/-!
# Right-hand sides with one operand (`Anneal.EquivV2.Unary`)

If a body computes a value from renamed operands, then the same computation on
the shared list of slots gives the same value and leaves memory unchanged.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

section
variable {r : Ren} {tys τ : List MirTy} {ls ρ : List LocalSlot}
  {m m' : MemoryState} {op op' : Operand} {js : List LocalId} {d : MirTy}
  {vt : List VTableDesc} {v : Val} {ls1 : List LocalSlot} {m1 : MemoryState}

theorem use_rn (hS : Sees r tys ls τ ρ)
    (h : rnOperand r op = some (op', js))
    (hm : m' = m ∨ stableOperand r op = true)
    (he : evalRvalueV2 tys ls m d (.use op) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' d (.use op') vt = .ok (v, ρ, m') := by
  revert he
  unfold evalRvalueV2
  dsimp only
  induction hO : evalOperandToSlotV2 tys ls m op with
  | error k => exact fun he => (by injection he)
  | ok q =>
    exact match q, hO with
    | (t, o, l, mm), hO => by
      have hr := operand_rn hS h hm hO
      rw [hr.2.2]
      dsimp only
      induction !MirTy.beq t d with
      | true => exact fun he => (by injection he)
      | false =>
        induction o with
        | none => exact fun he => (by injection he)
        | some v' =>
          exact fun he => leaf he hr.1 hr.2.1

theorem useRetag_rn (hS : Sees r tys ls τ ρ)
    (h : rnOperand r op = some (op', js))
    (hm : m' = m)
    (he : evalRvalueV2 tys ls m d (.useRetag op) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' d (.useRetag op') vt = .ok (v, ρ, m') := by
  subst hm
  revert he
  unfold evalRvalueV2
  dsimp only
  induction hO : evalOperandToSlotV2 tys ls _ op with
  | error k => exact fun he => (by injection he)
  | ok q =>
    exact match q, hO with
    | (t, o, l, mm), hO => by
      have hr := operand_rn hS h (.inl rfl) hO
      rw [hr.2.2]
      have hmm := hr.1
      subst hmm
      dsimp only
      induction !MirTy.beq t d with
      | true => exact fun he => (by injection he)
      | false =>
        induction o with
        | none => exact fun he => (by injection he)
        | some v' =>
          dsimp only
          induction !(if !tyHasDynV2 t then refsValidInMem mm t v'
              else refsValidInMemWithVTables vt mm t v') with
          | true => exact fun he => (by injection he)
          | false =>
            exact fun he => leaf he hr.1 hr.2.1

theorem intCast_rn (hS : Sees r tys ls τ ρ) {ty : MirTy}
    (h : rnOperand r op = some (op', js))
    (hm : m' = m ∨ stableOperand r op = true)
    (he : evalRvalueV2 tys ls m d (.cast .intToInt op ty) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' d (.cast .intToInt op' ty) vt = .ok (v, ρ, m') := by
  revert he
  unfold evalRvalueV2
  dsimp only
  induction hO : evalOperandToSlotV2 tys ls m op with
  | error k => exact fun he => (by injection he)
  | ok q =>
    exact match q, hO with
    | (t, o, l, mm), hO => by
      have hr := operand_rn hS h hm hO
      rw [hr.2.2]
      dsimp only
      induction (!isIntLikeTy t || !MirTy.beq d ty) with
      | true => exact fun he => (by injection he)
      | false =>
        induction o with
        | none => exact fun he => (by injection he)
        | some v' =>
          dsimp only
          induction evalIntToIntCast v' ty with
          | error k => exact fun he => (by injection he)
          | ok w =>
            exact fun he => leaf he hr.1 hr.2.1

theorem ptrCast_rn (hS : Sees r tys ls τ ρ) {ty : MirTy}
    (h : rnOperand r op = some (op', js))
    (hm : m' = m ∨ stableOperand r op = true)
    (he : evalRvalueV2 tys ls m d (.cast .ptrToPtr op ty) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' d (.cast .ptrToPtr op' ty) vt = .ok (v, ρ, m') := by
  revert he
  unfold evalRvalueV2
  dsimp only
  induction !MirTy.beq d ty with
  | true => exact fun he => (by injection he)
  | false =>
    induction hO : evalOperandToSlotV2 tys ls m op with
    | error k => exact fun he => (by injection he)
    | ok q =>
      exact match q, hO with
      | (t, o, l, mm), hO => by
        have hr := operand_rn hS h hm hO
        rw [hr.2.2]
        induction o with
        | none => exact fun he => (by injection he)
        | some v' =>
          dsimp only
          induction evalPtrToPtrCastV2 t v' ty with
          | error k => exact fun he => (by injection he)
          | ok w =>
            exact fun he => leaf he hr.1 hr.2.1

theorem refMeta_rn (hS : Sees r tys ls τ ρ) {mu : Mutability} {e : MirTy}
    (h : rnOperand r op = some (op', js))
    (hT : operandTy r op = some (.ref mu (.slice e)))
    (hm : m' = m)
    (he : evalRvalueV2 tys ls m d (.unaryOp .ptrMetadata op) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' d (.unaryOp .ptrMetadata op') vt = .ok (v, ρ, m') := by
  subst hm
  revert he
  unfold evalRvalueV2
  dsimp only
  induction hO : evalOperandToSlotV2 tys ls _ op with
  | error k => exact fun he => (by injection he)
  | ok q =>
    exact match q, hO with
    | (t, o, l, mm), hO => by
      have hr := operand_rn hS h (.inl rfl) hO
      have ht := operand_ty hS h hT hO
      subst ht
      rw [hr.2.2]
      have hmm := hr.1
      subst hmm
      induction o with
      | none => exact fun he => (by injection he)
      | some v' =>
        cases v' with
        | slicePtr p len =>
          dsimp only
          induction !MirTy.beq d (.int .isize false) with
          | true => exact fun he => (by injection he)
          | false =>
            induction refValidInMem mm mu (.slice e) (.slicePtr p len) with
            | error k => exact fun he => (by injection he)
            | ok _ =>
              exact fun he => leaf he hr.1 hr.2.1
        | _ => exact fun he => (by injection he)

theorem rawMeta_rn (hS : Sees r tys ls τ ρ) {mu : Mutability} {e : MirTy}
    (h : rnOperand r op = some (op', js))
    (hT : operandTy r op = some (.rawPtr mu (.slice e)))
    (hm : m' = m ∨ stableOperand r op = true)
    (he : evalRvalueV2 tys ls m d (.unaryOp .ptrMetadata op) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' d (.unaryOp .ptrMetadata op') vt = .ok (v, ρ, m') := by
  revert he
  unfold evalRvalueV2
  dsimp only
  induction hO : evalOperandToSlotV2 tys ls m op with
  | error k => exact fun he => (by injection he)
  | ok q =>
    exact match q, hO with
    | (t, o, l, mm), hO => by
      have hr := operand_rn hS h hm hO
      have ht := operand_ty hS h hT hO
      subst ht
      rw [hr.2.2]
      induction o with
      | none => exact fun he => (by injection he)
      | some v' =>
        cases v' with
        | slicePtr p len =>
          dsimp only
          induction !MirTy.beq d (.int .isize false) with
          | true => exact fun he => (by injection he)
          | false =>
            exact fun he => leaf he hr.1 hr.2.1
        | _ => exact fun he => (by injection he)

theorem unsize_rn (hS : Sees r tys ls τ ρ) {mu mu' : Mutability} {e e' : MirTy}
    {n : Nat}
    (h : rnOperand r op = some (op', js))
    (hT : operandTy r op = some (.ref mu (.array e n)))
    (hm : m' = m)
    (he : evalRvalueV2 tys ls m d (.cast .unsize op (.ref mu' (.slice e'))) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' d (.cast .unsize op' (.ref mu' (.slice e'))) vt = .ok (v, ρ, m') := by
  subst hm
  revert he
  unfold evalRvalueV2
  dsimp only
  induction !MirTy.beq d (.ref mu' (.slice e')) with
  | true => exact fun he => (by injection he)
  | false =>
    induction hO : evalOperandToSlotV2 tys ls _ op with
    | error k => exact fun he => (by injection he)
    | ok q =>
      exact match q, hO with
      | (t, o, l, mm), hO => by
        have hr := operand_rn hS h (.inl rfl) hO
        have ht := operand_ty hS h hT hO
        subst ht
        rw [hr.2.2]
        have hmm := hr.1
        subst hmm
        induction o with
        | none => exact fun he => (by injection he)
        | some v' =>
          cases v' with
          | ptr p =>
            dsimp only
            induction (!MirTy.beq e e' || !Nat.blt n (Nat.pow 2 64)) with
            | true => exact fun he => (by injection he)
            | false =>
              induction (Mutability.beq mu .shared && Mutability.beq mu' .mut) with
              | true => exact fun he => (by injection he)
              | false =>
                induction refValidInMem mm mu (.array e n) (.ptr p) with
                | error k => exact fun he => (by injection he)
                | ok _ =>
                  dsimp only
                  induction refValidInMem mm mu' (.slice e')
                      (.slicePtr p (UInt64.ofNat n)) with
                  | error k => exact fun he => (by injection he)
                  | ok _ =>
                    exact fun he => leaf he hr.1 hr.2.1
          | _ => exact fun he => (by injection he)

theorem repeat_rn (hS : Sees r tys ls τ ρ) {e a : MirTy} {c n : Nat}
    (h : rnOperand r op = some (op', js))
    (hm : m' = m ∨ stableOperand r op = true)
    (he : evalRvalueV2 tys ls m (.array a n) (.repeat_ op e c) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' (.array a n) (.repeat_ op' e c) vt = .ok (v, ρ, m') := by
  revert he
  unfold evalRvalueV2
  dsimp only
  induction (!MirTy.beq e a || !Nat.beq c n) with
  | true => exact fun he => (by injection he)
  | false =>
    induction hO : evalOperandToSlotV2 tys ls m op with
    | error k => exact fun he => (by injection he)
    | ok q =>
      exact match q, hO with
      | (t, o, l, mm), hO => by
        have hr := operand_rn hS h hm hO
        rw [hr.2.2]
        dsimp only
        induction !MirTy.beq t e with
        | true => exact fun he => (by injection he)
        | false =>
          induction o with
          | none => exact fun he => (by injection he)
          | some v' =>
            dsimp only
            induction !checkValV2 v' e with
            | true => exact fun he => (by injection he)
            | false =>
              exact fun he => leaf he hr.1 hr.2.1

theorem rangeTo_rn (hS : Sees r tys ls τ ρ)
    (h : rnOperand r op = some (op', js))
    (hT : operandTy r op = some (.int .isize false))
    (hm : m' = m ∨ stableOperand r op = true)
    (he : evalRvalueV2 tys ls m d (.aggregateRangeTo (.int .isize false) op) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' d (.aggregateRangeTo (.int .isize false) op') vt = .ok (v, ρ, m') := by
  revert he
  unfold evalRvalueV2
  dsimp only
  induction !MirTy.beq d (.rangeTo (.int .isize false)) with
  | true => exact fun he => (by injection he)
  | false =>
    induction hO : evalOperandToSlotV2 tys ls m op with
    | error k => exact fun he => (by injection he)
    | ok q =>
      exact match q, hO with
      | (t, o, l, mm), hO => by
        have hr := operand_rn hS h hm hO
        have ht := operand_ty hS h hT hO
        subst ht
        rw [hr.2.2]
        induction o with
        | none => exact fun he => (by injection he)
        | some v' =>
          cases v' with
          | scalar sv =>
            exact fun he => leaf he hr.1 hr.2.1
          | _ => exact fun he => (by injection he)

theorem rangeFrom_rn (hS : Sees r tys ls τ ρ)
    (h : rnOperand r op = some (op', js))
    (hT : operandTy r op = some (.int .isize false))
    (hm : m' = m ∨ stableOperand r op = true)
    (he : evalRvalueV2 tys ls m d (.aggregateRangeFrom (.int .isize false) op) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' d (.aggregateRangeFrom (.int .isize false) op') vt = .ok (v, ρ, m') := by
  revert he
  unfold evalRvalueV2
  dsimp only
  induction !MirTy.beq d (.rangeFrom (.int .isize false)) with
  | true => exact fun he => (by injection he)
  | false =>
    induction hO : evalOperandToSlotV2 tys ls m op with
    | error k => exact fun he => (by injection he)
    | ok q =>
      exact match q, hO with
      | (t, o, l, mm), hO => by
        have hr := operand_rn hS h hm hO
        have ht := operand_ty hS h hT hO
        subst ht
        rw [hr.2.2]
        induction o with
        | none => exact fun he => (by injection he)
        | some v' =>
          cases v' with
          | scalar sv =>
            exact fun he => leaf he hr.1 hr.2.1
          | _ => exact fun he => (by injection he)

theorem some_rn (hS : Sees r tys ls τ ρ) {e : MirTy}
    (h : rnOperand r op = some (op', js))
    (hm : m' = m ∨ stableOperand r op = true)
    (he : evalRvalueV2 tys ls m d (.aggregateOption 1 e (some op)) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' d (.aggregateOption 1 e (some op')) vt = .ok (v, ρ, m') := by
  have hE : ∀ (tys : List MirTy) (ls : List LocalSlot) (m : MemoryState)
      (op : Operand), evalRvalueV2 tys ls m d (.aggregateOption 1 e (some op)) vt =
      if !MirTy.beq d (.option e) then .error .unsupported
      else
        match evalOperandToSlotV2 tys ls m op with
        | .error k => .error k
        | .ok (pTy, some pVal, locals1, mem1) =>
          if !MirTy.beq pTy e || !checkValV2 pVal e then .error .unsupported
          else .ok (.optionVal (some pVal), locals1, mem1)
        | .ok (_, none, _, _) => .error .undefined
      := fun _ _ _ _ => rfl
  revert he
  rw [hE, hE]
  induction !MirTy.beq d (.option e) with
  | true => exact fun he => (by injection he)
  | false =>
    induction hO : evalOperandToSlotV2 tys ls m op with
    | error k => exact fun he => (by injection he)
    | ok q =>
      exact match q, hO with
      | (t, o, l, mm), hO => by
        have hr := operand_rn hS h hm hO
        rw [hr.2.2]
        induction o with
        | none => exact fun he => (by injection he)
        | some v' =>
          dsimp only
          induction (!MirTy.beq t e || !checkValV2 v' e) with
          | true => exact fun he => (by injection he)
          | false =>
            exact fun he => leaf he hr.1 hr.2.1

end

end Anneal.EquivV2
