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
# Operators under a renaming of locals (`Anneal.EquivV2.Binary`)

The semantics first tries an operator on integers, booleans, and characters,
and then on floats and function pointers.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Whether an operator moves a pointer. -/
@[expose] def isOffset : BinOp → Bool
  | .offset => true
  | _ => false

theorem isOffset_ne {op : BinOp} (h : isOffset op = false) : op ≠ .offset :=
  fun hc => by subst hc; injection h

/-- `evalRvalueV2` for operators other than pointer offsets. -/
theorem evalRvalue_binary {op : BinOp} (hop : op ≠ .offset) (tys : List MirTy)
    (ls : List LocalSlot) (m : MemoryState) (d : MirTy) (a b : Operand)
    (vt : List VTableDesc) :
    evalRvalueV2 tys ls m d (.binaryOp op a b) vt =
      match evalPrimitiveOperandV2 tys ls m a with
      | .ok (lVal, locals1, mem1) =>
        match evalPrimitiveOperandV2 tys locals1 mem1 b with
        | .error k => .error k
        | .ok (rVal, locals2, mem2) =>
          match evalBinOp op lVal rVal with
          | .error k => .error k
          | .ok res => .ok (res, locals2, mem2)
      | .error .unsupported =>
        match evalFloatBinOpRvalueV2 tys ls m d op a b with
        | .ok res => .ok res
        | .error .unsupported => evalFnPtrCmpRvalueV2 tys ls m d op a b
        | .error k => .error k
      | .error k => .error k := by
  induction op <;> first | rfl | exact absurd rfl hop

/-- What `evalPrimitiveOperandV2` makes of the result `o` of an operand, whose
type is primitive if `prim` holds. -/
@[expose] def primRes (prim : Bool) (o : Option Val) (l : List LocalSlot)
    (m : MemoryState) : ValRes :=
  match prim, o with
  | false, _ => .error .unsupported
  | true, some v => .ok (v, l, m)
  | true, none => .error .undefined

section
variable {r : Ren} {tys τ : List MirTy} {ls ρ l lb : List LocalSlot}
  {m m' : MemoryState} {op : BinOp} {a b a' b' : Operand} {d t tb : MirTy}
  {o ob : Option Val} {k : FaultKind}

theorem floatBin_error (hA : evalOperandToSlotV2 tys ls m a = .error k) :
    ∃ k', evalFloatBinOpRvalueV2 tys ls m d op a b = .error k' := by
  unfold evalFloatBinOpRvalueV2
  induction (!isFloatCmpBinOp op || !MirTy.beq d .bool) with
  | true => exact ⟨_, rfl⟩
  | false => rw [hA]; exact ⟨_, rfl⟩

theorem fnPtrBin_error (hA : evalOperandToSlotV2 tys ls m a = .error k) :
    ∃ k', evalFnPtrCmpRvalueV2 tys ls m d op a b = .error k' := by
  unfold evalFnPtrCmpRvalueV2
  induction (!isFnPtrCmpOpV2 op || !MirTy.beq d .bool) with
  | true => exact ⟨_, rfl⟩
  | false => rw [hA]; exact ⟨_, rfl⟩

theorem floatBin_error2 (hA : evalOperandToSlotV2 tys ls m a = .ok (t, o, l, m))
    (hB : evalOperandToSlotV2 tys l m b = .error k) :
    ∃ k', evalFloatBinOpRvalueV2 tys ls m d op a b = .error k' := by
  unfold evalFloatBinOpRvalueV2
  induction (!isFloatCmpBinOp op || !MirTy.beq d .bool) with
  | true => exact ⟨_, rfl⟩
  | false =>
    rw [hA]
    dsimp only
    induction floatWidthOfTy? t with
    | none => exact ⟨_, rfl⟩
    | some w =>
      induction o with
      | none => exact ⟨_, rfl⟩
      | some va => dsimp only; rw [hB]; exact ⟨_, rfl⟩

theorem fnPtrBin_error2
    (hA : evalOperandToSlotV2 tys ls m a = .ok (t, o, l, m))
    (hB : evalOperandToSlotV2 tys l m b = .error k) :
    ∃ k', evalFnPtrCmpRvalueV2 tys ls m d op a b = .error k' := by
  unfold evalFnPtrCmpRvalueV2
  induction (!isFnPtrCmpOpV2 op || !MirTy.beq d .bool) with
  | true => exact ⟨_, rfl⟩
  | false =>
    rw [hA]
    cases t with
    | fnPtr i =>
      induction o with
      | none => exact ⟨_, rfl⟩
      | some va => dsimp only; rw [hB]; exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩

/-- Both operands evaluate to the same values in the two lists. -/
structure Twice (tys τ : List MirTy) (ls l lb ρ : List LocalSlot)
    (m m' : MemoryState) (a b a' b' : Operand) (t tb : MirTy)
    (o ob : Option Val) : Prop where
  a1 : evalOperandToSlotV2 tys ls m a = .ok (t, o, l, m)
  b1 : evalOperandToSlotV2 tys l m b = .ok (tb, ob, lb, m)
  a2 : evalOperandToSlotV2 τ ρ m' a' = .ok (t, o, ρ, m')
  b2 : evalOperandToSlotV2 τ ρ m' b' = .ok (tb, ob, ρ, m')

/-- The two evaluations of an operator agree: both give the same value, or both
fail in the same way. -/
@[expose] def Agree (x y : ValRes) (lb ρ : List LocalSlot)
    (m m' : MemoryState) : Prop :=
  (∃ v, x = .ok (v, lb, m) ∧ y = .ok (v, ρ, m')) ∨
    ∃ k, x = .error k ∧ y = .error k

theorem floatBin_agree (h : Twice tys τ ls l lb ρ m m' a b a' b' t tb o ob) :
    Agree (evalFloatBinOpRvalueV2 tys ls m d op a b)
      (evalFloatBinOpRvalueV2 τ ρ m' d op a' b') lb ρ m m' := by
  unfold evalFloatBinOpRvalueV2
  induction (!isFloatCmpBinOp op || !MirTy.beq d .bool) with
  | true => exact .inr ⟨_, rfl, rfl⟩
  | false =>
    rw [h.a1, h.a2]
    dsimp only
    induction floatWidthOfTy? t with
    | none => exact .inr ⟨_, rfl, rfl⟩
    | some w =>
      induction o with
      | none => exact .inr ⟨_, rfl, rfl⟩
      | some va =>
        dsimp only
        rw [h.b1, h.b2]
        dsimp only
        induction floatWidthOfTy? tb with
        | none => exact .inr ⟨_, rfl, rfl⟩
        | some w' =>
          dsimp only
          induction !FloatWidth.beq w w' with
          | true => exact .inr ⟨_, rfl, rfl⟩
          | false =>
            induction ob with
            | none => exact .inr ⟨_, rfl, rfl⟩
            | some vb =>
              dsimp only
              induction evalFloatBinOp op w va vb with
              | error k => exact .inr ⟨_, rfl, rfl⟩
              | ok v => exact .inl ⟨v, rfl, rfl⟩

theorem fnPtrBin_agree (h : Twice tys τ ls l lb ρ m m' a b a' b' t tb o ob) :
    Agree (evalFnPtrCmpRvalueV2 tys ls m d op a b)
      (evalFnPtrCmpRvalueV2 τ ρ m' d op a' b') lb ρ m m' := by
  unfold evalFnPtrCmpRvalueV2
  induction (!isFnPtrCmpOpV2 op || !MirTy.beq d .bool) with
  | true => exact .inr ⟨_, rfl, rfl⟩
  | false =>
    rw [h.a1, h.a2]
    cases t with
    | fnPtr i =>
      induction o with
      | none => exact .inr ⟨_, rfl, rfl⟩
      | some va =>
        dsimp only
        rw [h.b1, h.b2]
        cases tb with
        | fnPtr i' =>
          induction ob with
          | none => exact .inr ⟨_, rfl, rfl⟩
          | some vb =>
            dsimp only
            induction !Nat.beq i i' with
            | true => exact .inr ⟨_, rfl, rfl⟩
            | false =>
              induction evalBinOp op va vb with
              | error k => exact .inr ⟨_, rfl, rfl⟩
              | ok v => exact .inl ⟨v, rfl, rfl⟩
        | _ => exact .inr ⟨_, rfl, rfl⟩
    | _ => exact .inr ⟨_, rfl, rfl⟩

theorem prim_of (hA : evalOperandToSlotV2 tys ls m a = .ok (t, o, l, m)) :
    evalPrimitiveOperandV2 tys ls m a =
      primRes (isPrimitiveReadableTy t) o l m := by
  unfold evalPrimitiveOperandV2 primRes
  rw [hA]
  dsimp only
  induction isPrimitiveReadableTy t with
  | false => rfl
  | true => induction o <;> rfl

/-- What a primitive operand reads. -/
theorem prim_inv {v : Val} {ls1 : List LocalSlot} {m1 : MemoryState}
    (he : evalPrimitiveOperandV2 tys ls m a = .ok (v, ls1, m1)) :
    ∃ t, evalOperandToSlotV2 tys ls m a = .ok (t, some v, ls1, m1) := by
  unfold evalPrimitiveOperandV2 at he
  induction hE : evalOperandToSlotV2 tys ls m a with
  | error k => rw [hE] at he; injection he
  | ok q =>
    exact match q, hE with
    | (t, o, l, mm), hE => by
      rw [hE] at he
      dsimp only at he
      induction hP : !isPrimitiveReadableTy t with
      | true => rw [hP] at he; injection he
      | false =>
        rw [hP] at he
        induction o with
        | none => injection he
        | some w =>
          injection he with he
          injection he with h1 h2
          injection h2 with h2 h3
          subst h1
          subst h2
          subst h3
          exact ⟨t, rfl⟩

/-- A binary operator. -/
theorem binary_rn (hop : op ≠ .offset) (hS : Sees r tys ls τ ρ)
    {js : List LocalId} {vt : List VTableDesc} {v : Val} {ls1 : List LocalSlot}
    {m1 : MemoryState} (h : rnArgs r [a, b] = some ([a', b'], js))
    (hm : m' = m ∨ stableArgs r [a, b] = true)
    (he : evalRvalueV2 tys ls m d (.binaryOp op a b) vt = .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' d (.binaryOp op a' b') vt = .ok (v, ρ, m') := by
  rw [evalRvalue_binary hop] at he
  rw [evalRvalue_binary hop]
  exact match rnArgs_two h with
  | ⟨js1, js2, h1, h2, hjs⟩ => by
    subst hjs
    have hm1 := stable_tail hm h1
    have hm2 := stable_tail hm1.2 h2
    induction hA : evalOperandToSlotV2 tys ls m a with
    | error k =>
      have hP : evalPrimitiveOperandV2 tys ls m a = .error k := by
        unfold evalPrimitiveOperandV2; rw [hA]
      rw [hP] at he
      induction k with
      | unsupported =>
        dsimp only at he
        exact match floatBin_error (op := op) (b := b) (d := d) hA,
            fnPtrBin_error (op := op) (b := b) (d := d) hA with
        | ⟨k1, h3⟩, ⟨k2, h4⟩ => by
          rw [h3, h4] at he
          induction k1 <;> injection he
      | _ => injection he
    | ok q =>
      exact match q, hA with
      | (t, o, l, mm), hA => by
        have hr1 := operand_rn hS h1 hm1.1 hA
        have hmm := hr1.1.symm
        subst hmm
        induction hB : evalOperandToSlotV2 tys l m b with
        | error k =>
          have hPB : evalPrimitiveOperandV2 tys l m b = .error k := by
            unfold evalPrimitiveOperandV2; rw [hB]
          have hPA : (∃ va, evalPrimitiveOperandV2 tys ls m a =
              .ok (va, l, m)) ∨
              ∃ k, evalPrimitiveOperandV2 tys ls m a = .error k := by
            rw [prim_of hA]
            induction isPrimitiveReadableTy t with
            | false => exact .inr ⟨_, rfl⟩
            | true =>
              induction o with
              | none => exact .inr ⟨_, rfl⟩
              | some va => exact .inl ⟨va, rfl⟩
          exact match hPA with
          | .inl ⟨va, h3⟩ => by
            rw [h3] at he
            dsimp only at he
            rw [hPB] at he
            injection he
          | .inr ⟨k', h3⟩ => by
            rw [h3] at he
            induction k' with
            | unsupported =>
              dsimp only at he
              exact match floatBin_error2 (op := op) (d := d) hA hB,
                  fnPtrBin_error2 (op := op) (d := d) hA hB with
              | ⟨k1, h4⟩, ⟨k2, h5⟩ => by
                rw [h4, h5] at he
                induction k1 <;> injection he
            | _ => injection he
        | ok q2 =>
          exact match q2, hB with
          | (tb, ob, lb, mb), hB => by
            have hr2 := operand_rn (hS.drop hr1.2.1) h2 hm2.1 hB
            have hmb := hr2.1.symm
            subst hmb
            have hT : Twice tys τ ls l lb ρ m m' a b a' b' t tb o ob :=
              ⟨hA, hB, hr1.2.2, hr2.2.2⟩
            have hMoved := hr1.2.1.trans hr2.2.1
            have hEnd : ∀ {x y : ValRes}, Agree x y lb ρ m m' →
                x = .ok (v, ls1, m1) → m1 = m ∧ Moved (js1 ++ js2) ls ls1 ∧
                  y = .ok (v, ρ, m') := by
              intro x y hxy hx
              exact match hxy with
              | .inl ⟨w, h3, h4⟩ => by
                rw [h3] at hx
                injection hx with hx
                injection hx with h5 h6
                injection h6 with h6 h7
                subst h5
                subst h6
                subst h7
                exact ⟨rfl, hMoved, h4⟩
              | .inr ⟨k, h3, _⟩ => by rw [h3] at hx; injection hx
            refine hEnd ?_ he
            rw [prim_of hA, prim_of hr1.2.2]
            induction isPrimitiveReadableTy t with
            | false =>
              unfold primRes
              dsimp only
              exact match floatBin_agree (op := op) (d := d) hT with
              | .inl ⟨w, h3, h4⟩ => by
                rw [h3, h4]
                exact .inl ⟨w, rfl, rfl⟩
              | .inr ⟨k, h3, h4⟩ => by
                rw [h3, h4]
                induction k with
                | unsupported => exact fnPtrBin_agree hT
                | _ => exact .inr ⟨_, rfl, rfl⟩
            | true =>
              induction o with
              | none => exact .inr ⟨_, rfl, rfl⟩
              | some va =>
                unfold primRes
                dsimp only
                rw [prim_of hB, prim_of hr2.2.2]
                induction isPrimitiveReadableTy tb with
                | false => exact .inr ⟨_, rfl, rfl⟩
                | true =>
                  induction ob with
                  | none => exact .inr ⟨_, rfl, rfl⟩
                  | some vb =>
                    unfold primRes
                    dsimp only
                    induction evalBinOp op va vb with
                    | error k => exact .inr ⟨_, rfl, rfl⟩
                    | ok w => exact .inl ⟨w, rfl, rfl⟩

/-- `evalRvalueV2` for negation. -/
theorem evalRvalue_unary {op : UnOp} (hop : op ≠ .ptrMetadata)
    (tys : List MirTy) (ls : List LocalSlot) (m : MemoryState) (d : MirTy)
    (a : Operand) (vt : List VTableDesc) :
    evalRvalueV2 tys ls m d (.unaryOp op a) vt =
      match evalPrimitiveOperandV2 tys ls m a with
      | .ok (v, locals1, mem1) =>
        match evalUnOp op v with
        | .error k => .error k
        | .ok res => .ok (res, locals1, mem1)
      | .error .unsupported => evalFloatUnOpRvalueV2 tys ls m d op a
      | .error k => .error k := by
  induction op <;> first | rfl | exact absurd rfl hop

/-- A unary operator. -/
theorem unary_rn {op : UnOp} (hop : op ≠ .ptrMetadata)
    (hS : Sees r tys ls τ ρ) {js : List LocalId} {vt : List VTableDesc}
    {v : Val} {ls1 : List LocalSlot} {m1 : MemoryState}
    (h : rnOperand r a = some (a', js))
    (hm : m' = m ∨ stableOperand r a = true)
    (he : evalRvalueV2 tys ls m d (.unaryOp op a) vt = .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' d (.unaryOp op a') vt = .ok (v, ρ, m') := by
  rw [evalRvalue_unary hop] at he
  rw [evalRvalue_unary hop]
  induction hA : evalOperandToSlotV2 tys ls m a with
  | error k =>
    have hP : evalPrimitiveOperandV2 tys ls m a = .error k := by
      unfold evalPrimitiveOperandV2; rw [hA]
    rw [hP] at he
    induction k with
    | unsupported =>
      dsimp only at he
      unfold evalFloatUnOpRvalueV2 at he
      induction op with
      | neg => dsimp only at he; rw [hA] at he; injection he
      | _ => injection he
    | _ => injection he
  | ok q =>
    exact match q, hA with
    | (t, o, l, mm), hA => by
      have hr := operand_rn hS h hm hA
      have hmm := hr.1.symm
      subst hmm
      rw [prim_of hA] at he
      rw [prim_of hr.2.2]
      revert he
      induction isPrimitiveReadableTy t with
      | false =>
        unfold primRes evalFloatUnOpRvalueV2
        dsimp only
        induction op with
        | neg =>
          dsimp only
          rw [hA, hr.2.2]
          dsimp only
          induction floatWidthOfTy? t with
          | none => exact fun he => (by injection he)
          | some w =>
            dsimp only
            induction !MirTy.beq d (.float w) with
            | true => exact fun he => (by injection he)
            | false =>
              induction o with
              | none => exact fun he => (by injection he)
              | some v' =>
                dsimp only
                induction evalFloatUnOp .neg w v' with
                | error k => exact fun he => (by injection he)
                | ok x => exact fun he => leaf he rfl hr.2.1
        | _ => exact fun he => (by injection he)
      | true =>
        induction o with
        | none => exact fun he => (by injection he)
        | some v' =>
          unfold primRes
          dsimp only
          induction evalUnOp op v' with
          | error k => exact fun he => (by injection he)
          | ok x => exact fun he => leaf he rfl hr.2.1

end

end Anneal.EquivV2
