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
# Aggregates under a renaming of locals (`Anneal.EquivV2.Aggregate`)
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

section
variable {r : Ren} {tys τ : List MirTy} {ls ρ : List LocalSlot}
  {m m' : MemoryState} {ops ops' : List Operand} {js : List LocalId}
  {d : MirTy} {vt : List VTableDesc} {v : Val} {ls1 : List LocalSlot}
  {m1 : MemoryState}

theorem tuple_rn (hS : Sees r tys ls τ ρ) {fs : List MirTy}
    (h : rnArgs r ops = some (ops', js))
    (hm : m' = m ∨ stableArgs r ops = true)
    (he : evalRvalueV2 tys ls m (.tuple fs) (.aggregateTuple ops) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' (.tuple fs) (.aggregateTuple ops') vt =
        .ok (v, ρ, m') := by
  revert he
  unfold evalRvalueV2
  dsimp only
  cases hO : evalArgOperandsV2 tys ls m ops with
  | error k => exact fun he => (by injection he)
  | ok q =>
    exact match q, hO with
    | (vs, l, mm), hO => by
      have hr := args_rn hS h hm hO
      rw [hr.2.2]
      dsimp only
      cases !checkValV2List (argValues vs) fs with
      | true => exact fun he => (by injection he)
      | false =>
        exact fun he => leaf he hr.1 hr.2.1

theorem struct_rn (hS : Sees r tys ls τ ρ)
    {s : StructLayout} {fs : List MirTy}
    (h : rnArgs r ops = some (ops', js))
    (hm : m' = m ∨ stableArgs r ops = true)
    (he : evalRvalueV2 tys ls m d (.aggregateStruct (.struct_ s fs) ops) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' d (.aggregateStruct (.struct_ s fs) ops') vt =
        .ok (v, ρ, m') := by
  revert he
  unfold evalRvalueV2
  dsimp only
  cases !MirTy.beq d (.struct_ s fs) with
  | true => exact fun he => (by injection he)
  | false =>
    cases hO : evalArgOperandsV2 tys ls m ops with
    | error k => exact fun he => (by injection he)
    | ok q =>
      exact match q, hO with
      | (vs, l, mm), hO => by
        have hr := args_rn hS h hm hO
        rw [hr.2.2]
        dsimp only
        cases (!typedArgsMatchV2 vs fs || !checkValV2List (argValues vs) fs) with
        | true => exact fun he => (by injection he)
        | false =>
          exact fun he => leaf he hr.1 hr.2.1

/-- A variant without fields of an enum without data. -/
theorem fieldless_rn {e : MirTy} {i : Nat}
    (h : rnArgs r ops = some (ops', js))
    (he : evalFieldlessEnumAggregateV2 ls m d e i ops = .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalFieldlessEnumAggregateV2 ρ m' d e i ops' = .ok (v, ρ, m') := by
  cases ops with
  | cons op ops => cases e <;> injection he
  | nil =>
    injection h with h
    injection h with h1 h2
    subst h1
    subst h2
    cases e with
    | enum ety =>
      revert he
      unfold evalFieldlessEnumAggregateV2
      dsimp only
      cases (!([] : List Operand).isEmpty || !MirTy.beq d (.enum ety) ||
          !enumAdmitted ety || !Nat.blt i ety.discriminants.length) with
      | true => exact fun he => (by injection he)
      | false => exact fun he => leaf he rfl (.none _)
    | _ => injection he

/-- A variant of an enum. -/
theorem adtEnum_rn (hS : Sees r tys ls τ ρ) {e : MirTy} {i : Nat}
    (h : rnArgs r ops = some (ops', js))
    (hm : m' = m ∨ stableArgs r ops = true)
    (he : evalRvalueV2 tys ls m d (.aggregateAdtEnum e i ops) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' d (.aggregateAdtEnum e i ops') vt =
        .ok (v, ρ, m') := by
  revert he
  unfold evalRvalueV2
  dsimp only
  cases adtVariantsV2 e with
  | none => exact fun he => fieldless_rn h he
  | some vs =>
    cases layoutOfTyV2 e with
    | none => exact fun he => fieldless_rn h he
    | some lay =>
      dsimp only
      cases Trusted.MirSemantics.getElem? vs i with
      | none => exact fun he => (by injection he)
      | some t =>
        cases t with
        | struct_ s fs =>
          dsimp only
          cases !MirTy.beq d e with
          | true => exact fun he => (by injection he)
          | false =>
            cases hO : evalArgOperandsV2 tys ls m ops with
            | error k => exact fun he => (by injection he)
            | ok q =>
              exact match q, hO with
              | (vs, l, mm), hO => by
                have hr := args_rn hS h hm hO
                rw [hr.2.2]
                dsimp only
                cases (!typedArgsMatchV2 vs fs ||
                    !checkValV2List (argValues vs) fs) with
                | true => exact fun he => (by injection he)
                | false => exact fun he => leaf he hr.1 hr.2.1
        | _ => exact fun he => (by injection he)

theorem rnArgs_length : ∀ {r : Ren} {ops ops' : List Operand}
    {js : List LocalId}, rnArgs r ops = some (ops', js) →
      ops'.length = ops.length
  | _, [], _, _, h => by
    injection h with h
    injection h with h _
    subst h
    rfl
  | _, _ :: _, _, _, h => by
    exact match rnArgs_cons h with
    | ⟨_, _, _, _, _, h2, h3, _⟩ => by
      subst h3
      exact congrArg Nat.succ (rnArgs_length h2)

theorem array_rn (hS : Sees r tys ls τ ρ) {e a : MirTy} {n : Nat}
    (h : rnArgs r ops = some (ops', js))
    (hm : m' = m ∨ stableArgs r ops = true)
    (he : evalRvalueV2 tys ls m (.array a n) (.aggregateArray e ops) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' (.array a n) (.aggregateArray e ops') vt =
        .ok (v, ρ, m') := by
  revert he
  unfold evalRvalueV2
  dsimp only
  rw [rnArgs_length h]
  cases (!MirTy.beq e a || !Nat.beq ops.length n) with
  | true => exact fun he => (by injection he)
  | false =>
    cases hO : evalArgOperandsV2 tys ls m ops with
    | error k => exact fun he => (by injection he)
    | ok q =>
      exact match q, hO with
      | (vs, l, mm), hO => by
        have hr := args_rn hS h hm hO
        rw [hr.2.2]
        dsimp only
        cases !checkValUniformV2 (fun v => checkValV2 v a)
            (argValues vs) with
        | true => exact fun he => (by injection he)
        | false =>
          exact fun he => leaf he hr.1 hr.2.1

theorem range_rn (hS : Sees r tys ls τ ρ) {a b a' b' : Operand}
    (h : rnArgs r [a, b] = some ([a', b'], js))
    (hTa : operandTy r a = some (.int .isize false))
    (hTb : operandTy r b = some (.int .isize false))
    (hm : m' = m ∨ stableArgs r [a, b] = true)
    (he : evalRvalueV2 tys ls m d (.aggregateRange (.int .isize false) a b) vt =
      .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' d (.aggregateRange (.int .isize false) a' b') vt =
        .ok (v, ρ, m') := by
  exact match rnArgs_two h with
  | ⟨js1, js2, h1, h2, hjs⟩ => by
    subst hjs
    have hm1 := stable_tail hm h1
    have hm2 := stable_tail hm1.2 h2
    revert he
    unfold evalRvalueV2
    dsimp only
    cases !MirTy.beq d (.range (.int .isize false)) with
    | true => exact fun he => (by injection he)
    | false =>
      cases hA : evalOperandToSlotV2 tys ls m a with
      | error k => exact fun he => (by injection he)
      | ok q =>
        exact match q, hA with
        | (t, o, l, mm), hA => by
          have hr1 := operand_rn hS h1 hm1.1 hA
          have hmm := hr1.1.symm
          subst hmm
          have ht := operand_ty hS h1 hTa hA
          subst ht
          rw [hr1.2.2]
          cases o with
          | none => exact fun he => (by injection he)
          | some va =>
            cases va with
            | scalar sa =>
              dsimp only
              cases hB : evalOperandToSlotV2 tys l m b with
              | error k => exact fun he => (by injection he)
              | ok q2 =>
                exact match q2, hB with
                | (tb, ob, lb, mb), hB => by
                  have hS2 := hS.drop hr1.2.1
                  have hr2 := operand_rn hS2 h2 hm2.1 hB
                  have hTb' : operandTy (r.drop js1) b =
                      some (.int .isize false) := by
                    cases b <;> exact hTb
                  have htb := operand_ty hS2 h2 hTb' hB
                  subst htb
                  rw [hr2.2.2]
                  cases ob with
                  | none => exact fun he => (by injection he)
                  | some vb =>
                    cases vb with
                    | scalar sb =>
                      exact fun he => leaf he hr2.1 (hr1.2.1.trans hr2.2.1)
                    | _ => exact fun he => (by injection he)
            | _ => exact fun he => (by injection he)

/-- A value that is written without reading an operand. -/
theorem nullary_rn {rv : Rvalue}
    (hE : ∀ (tys : List MirTy) (ls : List LocalSlot) (m : MemoryState),
      evalRvalueV2 tys ls m d rv vt =
        match evalRvalueV2 [] [] .empty d rv vt with
        | .ok (v, _, _) => .ok (v, ls, m)
        | .error k => .error k)
    (he : evalRvalueV2 tys ls m d rv vt = .ok (v, ls1, m1)) :
    m1 = m ∧ Moved [] ls ls1 ∧ evalRvalueV2 τ ρ m' d rv vt = .ok (v, ρ, m') := by
  rw [hE] at he
  rw [hE]
  revert he
  cases evalRvalueV2 [] [] .empty d rv vt with
  | error k => exact fun he => (by injection he)
  | ok q => exact match q with | (_, _, _) => fun he => leaf he rfl (.none _)

theorem none_eq (e : MirTy) (tys : List MirTy) (ls : List LocalSlot)
    (m : MemoryState) :
    evalRvalueV2 tys ls m d (.aggregateOption 0 e none) vt =
      match evalRvalueV2 [] [] .empty d (.aggregateOption 0 e none) vt with
      | .ok (v, _, _) => .ok (v, ls, m)
      | .error k => .error k := by
  have hE : ∀ (tys : List MirTy) (ls : List LocalSlot) (m : MemoryState),
      evalRvalueV2 tys ls m d (.aggregateOption 0 e none) vt =
        if !MirTy.beq d (.option e) then .error .unsupported
        else .ok (.optionVal none, ls, m) := fun _ _ _ => rfl
  rw [hE, hE]
  cases !MirTy.beq d (.option e) <;> rfl

theorem ordering_eq (tag : Nat) (tys : List MirTy) (ls : List LocalSlot)
    (m : MemoryState) :
    evalRvalueV2 tys ls m d (.aggregateOrdering tag) vt =
      match evalRvalueV2 [] [] .empty d (.aggregateOrdering tag) vt with
      | .ok (v, _, _) => .ok (v, ls, m)
      | .error k => .error k := by
  unfold evalRvalueV2
  dsimp only
  cases !MirTy.beq d .ordering with
  | true => rfl
  | false => cases orderingOfTagBits tag <;> rfl

theorem unit_eq (tys : List MirTy) (ls : List LocalSlot) (m : MemoryState) :
    evalRvalueV2 tys ls m .unit (.aggregateTuple []) vt =
      match evalRvalueV2 [] [] .empty .unit (.aggregateTuple []) vt with
      | .ok (v, _, _) => .ok (v, ls, m)
      | .error k => .error k := rfl

end

end Anneal.EquivV2
