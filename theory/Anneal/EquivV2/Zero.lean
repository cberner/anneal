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
public import Anneal.AutoV2.Ints
public import Anneal.EquivV2.Arith
public import Anneal.EquivV2.Binary
public import Anneal.EquivV2.Operand
public import Anneal.EquivV2.Table

public section

/-!
# Comparisons with zero (`Anneal.EquivV2.Zero`)

An unsigned integer is greater than zero if it is not equal to zero.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- An unsigned integer with the value zero. -/
@[expose] noncomputable def zeroVal : Val → Bool
  | .scalar sv => !sv.signed && Nat.beq (bitsOf sv) 0
  | _ => false

/-- A constant with the value zero. -/
@[expose] noncomputable def isZero : Operand → Bool
  | .constant c =>
    match constOk c, evalOperandToSlotV2 [] [] .empty (.constant c) with
    | true, .ok (_, some v, _, _) => zeroVal v
    | _, _ => false
  | _ => false

theorem isZero_ok {a : Operand} (h : isZero a = true) {τ : List MirTy}
    {ρ ls : List LocalSlot} {m m1 : MemoryState} {x : Val}
    (he : evalPrimitiveOperandV2 τ ρ m a = .ok (x, ls, m1)) :
    zeroVal x = true := by
  cases a with
  | constant c =>
    unfold isZero at h
    dsimp only at h
    cases hc : constOk c with
    | false => rw [hc] at h; injection h
    | true =>
      rw [hc] at h
      have hR := const_relist [] τ [] ρ .empty m hc
      unfold evalPrimitiveOperandV2 at he
      rw [hR] at he
      cases hE : evalOperandToSlotV2 [] [] .empty (.constant c) with
      | error k => rw [hE] at h; injection h
      | ok q =>
        exact match q, hE with
        | (t, none, _, _), hE => by rw [hE] at h; injection h
        | (t, some v, _, _), hE => by
          rw [hE] at h he
          have he : (if !isPrimitiveReadableTy t then
              Except.error FaultKind.unsupported
            else .ok (v, ρ, m)) = .ok (x, ls, m1) := he
          cases hP : !isPrimitiveReadableTy t with
          | true => rw [hP] at he; injection he
          | false =>
            rw [hP] at he
            injection he with he
            injection he with he _
            subst he
            exact h
  | _ => injection h

theorem decode_unsigned (w : IntWidth) (b : BitVec 128) :
    decodeScalar ⟨w, false, b⟩ = Int.ofNat (bitsOf ⟨w, false, b⟩) := rfl

/-- What comparisons of `y` with the zero `x` are. -/
theorem compare_zero {x : Val} (h : zeroVal x = true) (y : Val) :
    evalBinOp .lt x y = evalBinOp .ne y x ∧
      evalBinOp .le y x = evalBinOp .eq y x := by
  cases x with
  | scalar sv =>
    exact match sv, h with
    | ⟨_, true, _⟩, h => by injection h
    | ⟨w, false, b⟩, h => by
      have h0 : bitsOf ⟨w, false, b⟩ = 0 := nat_eq_of_beq h
      cases y with
      | scalar sv' =>
        exact match sv' with
        | ⟨w', s', b'⟩ => by
          cases hTy : (IntWidth.beq w w' && (false == s')) with
          | false =>
            have hTy' := (scalarTy_comm w' w s' false).trans hTy
            rw [evalBinOp_scalar rfl _ _ _ _ _ _ hTy,
              evalBinOp_scalar rfl _ _ _ _ _ _ hTy',
              evalBinOp_scalar rfl _ _ _ _ _ _ hTy',
              evalBinOp_scalar rfl _ _ _ _ _ _ hTy']
            exact ⟨rfl, rfl⟩
          | true =>
            exact match scalarTy_eq hTy with
            | ⟨h1, h2⟩ => by
              subst h1
              subst h2
              refine ⟨?_, ?_⟩
              · change (if !(IntWidth.beq w w && true) then Except.error _
                  else Except.ok (Val.bool (decide
                    (decodeScalar ⟨w, false, b⟩ <
                      decodeScalar ⟨w, false, b'⟩)))) =
                  if !(IntWidth.beq w w && true) then Except.error _
                  else Except.ok (Val.bool (!(decodeScalar ⟨w, false, b'⟩ ==
                    decodeScalar ⟨w, false, b⟩)))
                rw [decode_unsigned, decode_unsigned, h0,
                  AutoV2.int_ofNat_decide_lt, AutoV2.int_ofNat_beq]
                cases bitsOf ⟨w, false, b'⟩ <;> rfl
              · change (if !(IntWidth.beq w w && true) then Except.error _
                  else Except.ok (Val.bool (decide
                    (decodeScalar ⟨w, false, b'⟩ ≤
                      decodeScalar ⟨w, false, b⟩)))) =
                  if !(IntWidth.beq w w && true) then Except.error _
                  else Except.ok (Val.bool (decodeScalar ⟨w, false, b'⟩ ==
                    decodeScalar ⟨w, false, b⟩))
                rw [decode_unsigned, decode_unsigned, h0,
                  AutoV2.int_ofNat_decide_le, AutoV2.int_ofNat_beq]
                cases bitsOf ⟨w, false, b'⟩ <;> rfl
      | _ => exact ⟨rfl, rfl⟩
  | _ => injection h

end Anneal.EquivV2
