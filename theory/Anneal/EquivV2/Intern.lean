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
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.EquivV2.Arith
public import Anneal.EquivV2.Binary
public import Anneal.EquivV2.Table

public section

/-!
# Finding a computed value in the table (`Anneal.EquivV2.Intern`)

`intern` returns the entry for a computation. It adds one if the table has none
yet.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Whether `rv` computes the value of an entry of type `d`. -/
@[expose] noncomputable def keyIs (d : MirTy) (rv : Rvalue) (e : Entry) :
    Bool :=
  match e.mem with
  | true => false
  | false =>
    match e.key with
    | some (rv', _) => rvalueEq rv' rv && MirTy.beq e.ty d
    | none => false

/-- The entry from position `n` on whose value `rv` computes. -/
@[expose] noncomputable def findKey (d : MirTy) (rv : Rvalue)
    (es : List Entry) (n : Nat) : Option Nat :=
  firstEntry (keyIs d rv) es n

theorem findKey_ok {d : MirTy} {rv : Rvalue} {es : List Entry} {n r : Nat}
    (h : findKey d rv es n = some r) : ∃ i e st, r = n + i ∧
      Trusted.MirSemantics.getElem? es i = some e ∧ e.mem = false ∧
        e.key = some (rv, st) ∧ e.ty = d := by
  exact match firstEntry_ok h with
  | ⟨i, e, h1, h2, h3⟩ => by
    unfold keyIs at h3
    cases hM : e.mem with
    | true => rw [hM] at h3; injection h3
    | false =>
      cases hK : e.key with
      | none => rw [hM, hK] at h3; injection h3
      | some q =>
        exact match q, hK with
        | (rv', st), hK => by
          rw [hM, hK] at h3
          have hE := rvalueEq_sound (bool_and_left h3)
          subst hE
          exact ⟨i, e, st, h1, h2, hM, hK,
            AutoV2.mirTy_beq_sound _ _ (bool_and_right h3)⟩

/-- What a value says about itself. -/
@[expose] noncomputable def factOf : Val → Fact
  | .bool b => .bool b
  | .scalar sv => .is (bitsOf sv)
  | _ => .none

theorem factOf_ok (v : Val) : (factOf v).Holds v := by
  cases v with
  | bool b => exact rfl
  | scalar sv => exact ⟨sv, rfl, rfl⟩
  | _ => exact trivial

/-- What is known about the value of a constant, or of an operator that is
applied to constants, such as the test before a division by a constant. -/
@[expose] noncomputable def constFact : Rvalue → Fact
  | .use (.constant c) =>
    match constOk c, evalOperandToSlotV2 [] [] .empty (.constant c) with
    | true, .ok (_, some v, _, _) => factOf v
    | _, _ => .none
  | .binaryOp op (.constant a) (.constant b) =>
    match !isOffset op && (constOk a && constOk b),
        evalPrimitiveOperandV2 [] [] .empty (.constant a),
        evalPrimitiveOperandV2 [] [] .empty (.constant b) with
    | true, .ok (x, _, _), .ok (y, _, _) =>
      match evalBinOp op x y with
      | .ok v => factOf v
      | .error _ => .none
    | _, _, _ => .none
  | _ => .none

/-- A constant has the same value everywhere. -/
theorem constPrim_ok {τ : List MirTy} {ρ : List LocalSlot} {m : MemoryState}
    {c : ConstOperand} {x : Val} {l : List LocalSlot} {mm : MemoryState}
    (hc : constOk c = true)
    (h : evalPrimitiveOperandV2 [] [] .empty (.constant c) = .ok (x, l, mm)) :
    evalPrimitiveOperandV2 τ ρ m (.constant c) = .ok (x, ρ, m) := by
  have hR := const_relist [] τ [] ρ .empty m hc
  unfold evalPrimitiveOperandV2 at h
  unfold evalPrimitiveOperandV2
  rw [hR]
  cases hE : evalOperandToSlotV2 [] [] .empty (.constant c) with
  | error k => rw [hE] at h; injection h
  | ok q =>
    exact match q, hE with
    | (t, o, _, _), hE => by
      rw [hE] at h
      unfold relist
      dsimp only at h
      dsimp only
      cases hP : !isPrimitiveReadableTy t with
      | true => rw [hP] at h; injection h
      | false =>
        rw [hP] at h
        cases o with
        | none => injection h
        | some u =>
          injection h with h
          injection h with h _
          subst h
          rfl

theorem constFact_ok {vt : List VTableDesc} {m : MemoryState}
    {τ : List MirTy} {ρ ls : List LocalSlot} {m1 : MemoryState} {d : MirTy}
    {rv : Rvalue} {v : Val}
    (h : evalRvalueV2 τ ρ m d rv vt = .ok (v, ls, m1)) :
    (constFact rv).Holds v := by
  unfold constFact
  cases rv with
  | binaryOp op a b =>
    cases a with
    | constant a =>
      cases b with
      | constant b =>
        dsimp only
        cases hG : !isOffset op && (constOk a && constOk b) with
        | false => exact trivial
        | true =>
          have hop := isOffset_ne (bool_not_true_eq_false (bool_and_left hG))
          have hc := bool_and_right hG
          cases hx : evalPrimitiveOperandV2 [] [] .empty (.constant a) with
          | error k => exact trivial
          | ok q =>
            cases hy : evalPrimitiveOperandV2 [] [] .empty (.constant b) with
            | error k => exact trivial
            | ok r =>
              exact match q, r, hx, hy with
              | (x, _, _), (y, _, _), hx, hy => by
                dsimp only
                cases hv : evalBinOp op x y with
                | error k => exact trivial
                | ok u =>
                  rw [evalRvalue_binary hop,
                    constPrim_ok (bool_and_left hc) hx] at h
                  dsimp only at h
                  rw [constPrim_ok (bool_and_right hc) hy] at h
                  dsimp only at h
                  rw [hv] at h
                  injection h with h
                  injection h with h _
                  subst h
                  exact factOf_ok u
      | _ => exact trivial
    | _ => exact trivial
  | use op =>
    cases op with
    | constant c =>
      dsimp only
      cases hc : constOk c with
      | false => exact trivial
      | true =>
        have hR := const_relist [] τ [] ρ .empty m hc
        unfold evalRvalueV2 at h
        dsimp only at h
        rw [hR] at h
        cases hE : evalOperandToSlotV2 [] [] .empty (.constant c) with
        | error k => exact trivial
        | ok q =>
          exact match q, hE with
          | (t, o, _, _), hE => by
            rw [hE] at h
            cases o with
            | none => exact trivial
            | some w =>
              unfold relist at h
              dsimp only at h
              cases hB : !MirTy.beq t d with
              | true => rw [hB] at h; injection h
              | false =>
                rw [hB] at h
                injection h with h
                injection h with h _
                subst h
                exact factOf_ok w
    | _ => exact trivial
  | _ => exact trivial

theorem constFact_inside (rv : Rvalue) : constFact rv ≠ .outside := by
  have hNo : Fact.none ≠ .outside := fun hc => by injection hc
  have hV : ∀ v : Val, factOf v ≠ .outside := fun v hc => by
    cases v <;> injection hc
  cases rv with
  | use op =>
    cases op with
    | constant c =>
      unfold constFact
      dsimp only
      cases constOk c with
      | false => exact hNo
      | true =>
        cases evalOperandToSlotV2 [] [] .empty (.constant c) with
        | error k => exact hNo
        | ok q =>
          exact match q with
          | (_, none, _, _) => hNo
          | (_, some v, _, _) => hV v
    | _ => exact hNo
  | binaryOp op a b =>
    cases a with
    | constant a =>
      cases b with
      | constant b =>
        unfold constFact
        dsimp only
        cases !isOffset op && (constOk a && constOk b) with
        | false => exact hNo
        | true =>
          cases evalPrimitiveOperandV2 [] [] .empty (.constant a) with
          | error k => exact hNo
          | ok q =>
            cases evalPrimitiveOperandV2 [] [] .empty (.constant b) with
            | error k => exact hNo
            | ok r =>
              exact match q, r with
              | (x, _, _), (y, _, _) => by
                dsimp only
                cases evalBinOp op x y with
                | error k => exact hNo
                | ok v => exact hV v
      | _ => exact hNo
    | _ => exact hNo
  | _ => exact hNo

/-- The entry for the value that `rv` computes, which does not depend on memory
if `st` holds. -/
@[expose] noncomputable def intern (es : List Entry) (d : MirTy) (rv : Rvalue)
    (st : Bool) : List Entry × Nat :=
  match findKey d rv es 0 with
  | some n => (es, n)
  | none => (es ++ [⟨d, false, some (rv, st), constFact rv, none⟩], es.length)

/-- The table after adding an entry agrees with the old one, and entry `n` is
the value `v` of type `d`. -/
structure Added (vt : List VTableDesc) (m : MemoryState) (es : List Entry)
    (ρ : List LocalSlot) (es' : List Entry) (ρ' : List LocalSlot) (n : Nat)
    (d : MirTy) (v : Val) : Prop where
  ok : TableOk vt m es' ρ'
  tys : Grows (tysOf es) (tysOf es')
  slots : Grows ρ ρ'
  ty : Trusted.MirSemantics.getElem? (tysOf es') n = some d
  slot : Trusted.MirSemantics.getElem? ρ' n = some (.immediate (some v))

theorem TableOk.add {vt : List VTableDesc} {m : MemoryState} {es : List Entry}
    {ρ : List LocalSlot} (h : TableOk vt m es ρ) {e : Entry} {v : Val}
    (he : e.Ok vt m (tysOf es) ρ (.immediate (some v)))
    (hF : e.fact ≠ .outside) :
    Added vt m es ρ (es ++ [e]) (ρ ++ [.immediate (some v)]) es.length e.ty
      v := by
  refine ⟨h.pushValue he hF, ?_, (getElem?_append _ ρ).1,
    tysOf_get (getElem?_append e es).2.1, ?_⟩
  · rw [tysOf_append]
    exact (getElem?_append e.ty (tysOf es)).1
  · rw [← h.len]
    exact (getElem?_append _ ρ).2.1

theorem intern_ok {vt : List VTableDesc} {m : MemoryState} {es : List Entry}
    {ρ : List LocalSlot} (h : TableOk vt m es ρ) {d : MirTy} {rv : Rvalue}
    {st : Bool} {v : Val} (hC : Computes vt m (tysOf es) ρ d rv st v)
    (hv : checkValV2 v d = true) :
    ∃ ρ', Added vt m es ρ (intern es d rv st).1 ρ' (intern es d rv st).2 d
      v := by
  unfold intern
  have hEval := hC _ _ m (Grows.refl _) (Grows.refl _) (.inl rfl)
  cases hF : findKey d rv es 0 with
  | none =>
    exact ⟨_, h.add (e := ⟨d, false, some (rv, st), constFact rv, none⟩)
      ⟨v, rfl, hv, constFact_ok hEval, fun hk => by
        injection hk with hk
        injection hk with h1 h2
        subst h1
        subst h2
        exact hC, fun hk => by injection hk⟩ (constFact_inside rv)⟩
  | some n =>
    exact match findKey_ok hF with
    | ⟨i, e, st', h1, h2, h3, h4, h5⟩ => by
      rw [Nat.zero_add] at h1
      subst h1
      subst h5
      exact match h.slot h2 with
      | ⟨s, h6, h7⟩ => by
        unfold Entry.Ok at h7
        rw [h3] at h7
        exact match h7 with
        | ⟨w, h8, h9, h10, h11, _⟩ => by
          have hOld := h11 h4 _ _ m (Grows.refl _) (Grows.refl _) (.inl rfl)
          rw [hEval] at hOld
          injection hOld with hOld
          injection hOld with hOld _
          subst hOld
          subst h8
          exact ⟨ρ, h, Grows.refl _, Grows.refl _, tysOf_get h2, h6⟩

end Anneal.EquivV2
