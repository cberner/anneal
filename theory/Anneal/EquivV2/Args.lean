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
public import Anneal.EquivV2.Operand

public section

/-!
# Operand lists under a renaming of locals (`Anneal.EquivV2.Args`)
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Result of an evaluator that returns a value, the frame, and memory. -/
abbrev ValRes := Except FaultKind (Val × List LocalSlot × MemoryState)

/-- Rename operands from left to right, and list the locals they move. -/
@[expose] def rnArgs : Ren → List Operand →
    Option (List Operand × List LocalId)
  | _, [] => some ([], [])
  | r, op :: ops =>
    match rnOperand r op with
    | none => none
    | some (op', js) =>
      match rnArgs (r.drop js) ops with
      | none => none
      | some (ops', js') => some (op' :: ops', js ++ js')

/-- Whether no operand depends on memory. -/
@[expose] def stableArgs : Ren → List Operand → Bool
  | _, [] => true
  | r, op :: ops =>
    stableOperand r op &&
      match rnOperand r op with
      | none => false
      | some (_, js) => stableArgs (r.drop js) ops

theorem rnArgs_cons {r : Ren} {op : Operand} {ops ops' : List Operand}
    {js : List LocalId} (h : rnArgs r (op :: ops) = some (ops', js)) :
    ∃ op' js1 ops1 js2, rnOperand r op = some (op', js1) ∧
      rnArgs (r.drop js1) ops = some (ops1, js2) ∧
      ops' = op' :: ops1 ∧ js = js1 ++ js2 := by
  unfold rnArgs at h
  cases h1 : rnOperand r op with
  | none => rw [h1] at h; injection h
  | some q =>
    exact match q, h1 with
    | (op', js1), h1 => by
      rw [h1] at h
      dsimp only at h
      cases h2 : rnArgs (r.drop js1) ops with
      | none => rw [h2] at h; injection h
      | some q2 =>
        exact match q2, h2 with
        | (ops1, js2), h2 => by
          rw [h2] at h
          injection h with h
          injection h with h3 h4
          exact ⟨op', js1, ops1, js2, rfl, h2, h3.symm, h4.symm⟩

theorem rnArgs_two {r : Ren} {a b a' b' : Operand} {js : List LocalId}
    (h : rnArgs r [a, b] = some ([a', b'], js)) :
    ∃ js1 js2, rnOperand r a = some (a', js1) ∧
      rnOperand (r.drop js1) b = some (b', js2) ∧ js = js1 ++ js2 := by
  have hNil : ∀ xs : List LocalId, xs ++ [] = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons x) ih
  exact match rnArgs_cons h with
  | ⟨_, js1, _, js2, h1, h2, h3, h4⟩ => by
    exact match rnArgs_cons h2 with
    | ⟨_, js3, _, _, h5, h6, h7, h8⟩ => by
      injection h6 with h6
      injection h6 with h9 h10
      rw [← h10, hNil] at h8
      rw [← h9] at h7
      rw [h7] at h3
      injection h3 with h3 h11
      injection h11 with h11 _
      rw [h8] at h4
      rw [h3, h11]
      exact ⟨js1, js3, h1, h5, h4⟩

theorem stableArgs_cons {r : Ren} {op op' : Operand} {ops : List Operand}
    {js : List LocalId} (h : stableArgs r (op :: ops) = true)
    (hop : rnOperand r op = some (op', js)) :
    stableOperand r op = true ∧ stableArgs (r.drop js) ops = true := by
  unfold stableArgs at h
  rw [hop] at h
  exact ⟨bool_and_left h, bool_and_right h⟩

section
variable {r : Ren} {tys τ : List MirTy} {ls ρ : List LocalSlot}
  {m m' : MemoryState}

/-- The step to the operands after the first one. -/
theorem stable_tail {op op' : Operand} {ops : List Operand} {js : List LocalId}
    (hm : m' = m ∨ stableArgs r (op :: ops) = true)
    (hop : rnOperand r op = some (op', js)) :
    (m' = m ∨ stableOperand r op = true) ∧
      (m' = m ∨ stableArgs (r.drop js) ops = true) := by
  induction hm with
  | inl h => exact ⟨.inl h, .inl h⟩
  | inr h =>
    have hs := stableArgs_cons h hop
    exact ⟨.inr hs.1, .inr hs.2⟩

theorem args_rn : ∀ {ops ops' : List Operand} {r : Ren} {ls ls1 : List LocalSlot}
    {js : List LocalId} {vs : List (MirTy × Val)} {m1 : MemoryState},
    Sees r tys ls τ ρ → rnArgs r ops = some (ops', js) →
    (m' = m ∨ stableArgs r ops = true) →
    evalArgOperandsV2 tys ls m ops = .ok (vs, ls1, m1) →
    m1 = m ∧ Moved js ls ls1 ∧
      evalArgOperandsV2 τ ρ m' ops' = .ok (vs, ρ, m')
  | [], ops', r, ls, ls1, js, vs, m1, _, h, _, he => by
    injection h with h
    injection h with h1 h2
    subst h1
    subst h2
    injection he with he
    injection he with h1 h2
    injection h2 with h2 h3
    subst h1
    subst h2
    subst h3
    exact ⟨rfl, .none _, rfl⟩
  | op :: ops, ops', r, ls, ls1, js, vs, m1, hS, h, hm, he => by
    exact match rnArgs_cons h with
    | ⟨op', js1, ops1, js2, h1, h2, h3, h4⟩ => by
      subst h3
      subst h4
      have hs := stable_tail hm h1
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
            have hr := operand_rn hS h1 hs.1 hO
            cases hT : evalArgOperandsV2 tys l mm ops with
            | error k => rw [hT] at he; injection he
            | ok q2 =>
              exact match q2, hT with
              | (vs', l2, m2), hT => by
                rw [hT] at he
                injection he with he
                injection he with h5 h6
                injection h6 with h6 h7
                subst h5
                subst h6
                subst h7
                have hmm := hr.1.symm
                subst hmm
                have ih := args_rn (hS.drop hr.2.1) h2 hs.2 hT
                refine ⟨ih.1, hr.2.1.trans ih.2.1, ?_⟩
                unfold evalArgOperandsV2
                rw [hr.2.2]
                dsimp only
                rw [ih.2.2]

theorem leaf {js : List LocalId} {w v : Val} {l ls1 : List LocalSlot}
    {mm m1 : MemoryState} (h : (.ok (w, l, mm) : ValRes) = .ok (v, ls1, m1))
    (hm : mm = m) (hM : Moved js ls l) :
    m1 = m ∧ Moved js ls ls1 ∧ (.ok (w, ρ, m') : ValRes) = .ok (v, ρ, m') := by
  injection h with h
  injection h with h1 h2
  injection h2 with h2 h3
  subst h1
  subst h2
  subst h3
  exact ⟨hm, hM, rfl⟩

end

end Anneal.EquivV2
