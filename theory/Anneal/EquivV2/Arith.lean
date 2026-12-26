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
public import Init.Data.Int.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.NatBitwise

public section

/-!
# Normal forms of binary operators (`Anneal.EquivV2.Arith`)

`a ^ b` and `b ^ a`, or `a > b` and `b < a`, are the same value, so a comparison
of two bodies must give them the same name.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

theorem int_add_comm (a b : Int) : a + b = b + a := by
  induction a with
  | ofNat x =>
    induction b with
    | ofNat y => exact congrArg Int.ofNat (Nat.add_comm x y)
    | negSucc y => rfl
  | negSucc x =>
    induction b with
    | ofNat y => rfl
    | negSucc y =>
      change Int.negSucc (x + y + 1) = Int.negSucc (y + x + 1)
      rw [Nat.add_comm x y]

theorem int_mul_comm (a b : Int) : a * b = b * a := by
  induction a with
  | ofNat x =>
    induction b with
    | ofNat y => exact congrArg Int.ofNat (Nat.mul_comm x y)
    | negSucc y =>
      change Int.negOfNat (x * (y + 1)) = Int.negOfNat ((y + 1) * x)
      rw [Nat.mul_comm x (y + 1)]
  | negSucc x =>
    induction b with
    | ofNat y =>
      change Int.negOfNat ((x + 1) * y) = Int.negOfNat (y * (x + 1))
      rw [Nat.mul_comm (x + 1) y]
    | negSucc y =>
      change Int.ofNat ((x + 1) * (y + 1)) = Int.ofNat ((y + 1) * (x + 1))
      rw [Nat.mul_comm (x + 1) (y + 1)]

theorem int_beq_comm (a b : Int) : (a == b) = (b == a) := by
  induction h1 : decide (a = b) with
  | true =>
    have h := of_decide_eq_true h1
    subst h
    rfl
  | false =>
    induction h2 : decide (b = a) with
    | true =>
      have h := of_decide_eq_true h2
      subst h
      rfl
    | false => exact h1.trans h2.symm

theorem int_bne_comm (a b : Int) : (a != b) = (b != a) :=
  congrArg (!·) (int_beq_comm a b)

/-- Two scalar types are the same. -/
theorem scalarTy_comm (w w' : IntWidth) (s s' : Bool) :
    (IntWidth.beq w w' && (s == s')) = (IntWidth.beq w' w && (s' == s)) := by
  induction w <;> induction w' <;> induction s <;> induction s' <;> rfl

theorem scalarTy_eq {w w' : IntWidth} {s s' : Bool}
    (h : (IntWidth.beq w w' && (s == s')) = true) : w = w' ∧ s = s' := by
  induction w <;> induction w' <;> induction s <;> induction s' <;>
    first | exact ⟨rfl, rfl⟩ | injection h

theorem absurd_ft {p : Prop} (h : false = true) : p := by injection h

theorem absurd_tf {p : Prop} (h : true = false) : p := by injection h

/-- Operators `op` with `a op b = b op a`. -/
@[expose] def commutes : BinOp → Bool
  | .eq | .ne | .bitXor | .bitAnd | .bitOr | .add | .mul | .addWithOverflow
  | .mulWithOverflow | .addUnchecked | .mulUnchecked => true
  | _ => false

/-- Operators that compute with `evalArithOp`. -/
@[expose] def isArith : BinOp → Bool
  | .add | .mul | .addWithOverflow | .mulWithOverflow | .addUnchecked
  | .mulUnchecked => true
  | _ => false

theorem evalArithOp_comm {op : BinOp} (h : isArith op = true) (w : IntWidth)
    (s : Bool) (l r : Int) : evalArithOp op w s l r = evalArithOp op w s r l := by
  induction op <;>
    first
    | (unfold evalArithOp; dsimp only; rw [int_add_comm l r]; induction s <;> rfl)
    | (unfold evalArithOp; dsimp only; rw [int_mul_comm l r]; induction s <;> rfl)
    | exact absurd_ft h

/-- The scalar branch of `evalBinOp` for an operator that is not a shift. -/
theorem evalBinOp_scalar {op : BinOp} (h : op.isShift = false) (w w' : IntWidth)
    (s s' : Bool) (b b' : BitVec 128) (hTy : (IntWidth.beq w w' && (s == s')) = false) :
    evalBinOp op (.scalar ⟨w, s, b⟩) (.scalar ⟨w', s', b'⟩) =
      .error .unsupported := by
  unfold evalBinOp
  dsimp only
  rw [h, hTy]
  rfl

theorem evalBinOp_arith {op : BinOp} (h : isArith op = true) (w : IntWidth)
    (s : Bool) (b b' : BitVec 128) :
    evalBinOp op (.scalar ⟨w, s, b⟩) (.scalar ⟨w, s, b'⟩) =
      evalArithOp op w s (decodeScalar ⟨w, s, b⟩) (decodeScalar ⟨w, s, b'⟩) := by
  have hTy : (IntWidth.beq w w && (s == s)) = true := by
    induction w <;> induction s <;> rfl
  unfold evalBinOp
  dsimp only
  rw [hTy]
  induction op <;> first | rfl | exact absurd_ft h

theorem evalBinOp_scalar_comm {op : BinOp} (h : commutes op = true)
    (l r : ScalarVal) :
    evalBinOp op (.scalar l) (.scalar r) =
      evalBinOp op (.scalar r) (.scalar l) := by
  have hShift : op.isShift = false := by
    induction op <;> first | rfl | exact absurd_ft h
  exact match l, r with
  | ⟨w, s, b⟩, ⟨w', s', b'⟩ => by
    induction hTy : (IntWidth.beq w w' && (s == s')) with
    | false =>
      rw [evalBinOp_scalar hShift _ _ _ _ _ _ hTy,
        evalBinOp_scalar hShift _ _ _ _ _ _
          ((scalarTy_comm w' w s' s).trans hTy)]
    | true =>
      exact match scalarTy_eq hTy with
      | ⟨hw, hs⟩ => by
        subst hw
        subst hs
        exact match hA : isArith op with
        | true => by
          rw [evalBinOp_arith hA, evalBinOp_arith hA, evalArithOp_comm hA]
        | false => by
          unfold evalBinOp
          dsimp only
          rw [hShift, hTy]
          induction op <;>
            first
            | exact congrArg (fun x => Except.ok (Val.bool x))
                (int_beq_comm _ _)
            | exact congrArg (fun x => Except.ok (Val.bool x))
                (int_bne_comm _ _)
            | (dsimp only; unfold bvXor; rw [NatBitwise.xor_comm]; rfl)
            | (dsimp only; unfold bvAnd; rw [NatBitwise.land_comm]; rfl)
            | (dsimp only; unfold bvOr; rw [NatBitwise.lor_comm]; rfl)
            | exact absurd_ft h
            | exact absurd_tf hA

theorem evalBinOp_bool_comm {op : BinOp} (h : commutes op = true)
    (l r : Bool) : evalBinOp op (.bool l) (.bool r) =
      evalBinOp op (.bool r) (.bool l) := by
  induction op <;> induction l <;> induction r <;> first | rfl | exact absurd_ft h

theorem evalBinOp_char_comm {op : BinOp} (h : commutes op = true)
    (l r : Char) : evalBinOp op (.char l) (.char r) =
      evalBinOp op (.char r) (.char l) := by
  induction op <;>
    first
    | rfl
    | exact congrArg (fun x => Except.ok (Val.bool x)) (int_beq_comm _ _)
    | exact congrArg (fun x => Except.ok (Val.bool x)) (int_bne_comm _ _)
    | exact absurd_ft h

theorem evalBinOp_comm {op : BinOp} (h : commutes op = true) (a b : Val) :
    evalBinOp op a b = evalBinOp op b a := by
  cases a <;> cases b <;>
    first
    | exact evalBinOp_scalar_comm h _ _
    | exact evalBinOp_bool_comm h _ _
    | exact evalBinOp_char_comm h _ _
    | rfl

/-- `a > b` is `b < a`, and `a >= b` is `b <= a`. -/
@[expose] def mirrored : BinOp → Option BinOp
  | .gt => some .lt
  | .ge => some .le
  | _ => none

theorem evalBinOp_scalar_mirror {op op' : BinOp} (h : mirrored op = some op')
    (l r : ScalarVal) :
    evalBinOp op (.scalar l) (.scalar r) =
      evalBinOp op' (.scalar r) (.scalar l) := by
  have hShift : op.isShift = false := by
    induction op <;> first | rfl | injection h
  have hShift' : op'.isShift = false := by
    cases op <;> cases h <;> rfl
  exact match l, r with
  | ⟨w, s, b⟩, ⟨w', s', b'⟩ => by
    induction hTy : (IntWidth.beq w w' && (s == s')) with
    | false =>
      rw [evalBinOp_scalar hShift _ _ _ _ _ _ hTy,
        evalBinOp_scalar hShift' _ _ _ _ _ _
          ((scalarTy_comm w' w s' s).trans hTy)]
    | true =>
      exact match scalarTy_eq hTy with
      | ⟨hw, hs⟩ => by
        subst hw
        subst hs
        unfold evalBinOp
        dsimp only
        rw [hShift, hShift', hTy]
        cases op <;> cases h <;> rfl

theorem evalBinOp_bool_mirror {op op' : BinOp} (h : mirrored op = some op')
    (l r : Bool) : evalBinOp op (.bool l) (.bool r) =
      evalBinOp op' (.bool r) (.bool l) := by
  cases op <;> cases h <;> cases l <;> cases r <;> rfl

theorem evalBinOp_mirror {op op' : BinOp} (h : mirrored op = some op')
    (a b : Val) : evalBinOp op a b = evalBinOp op' b a := by
  cases a <;> cases b <;>
    first
    | exact evalBinOp_scalar_mirror h _ _
    | exact evalBinOp_bool_mirror h _ _
    | rfl
    | (cases op <;> cases h <;> rfl)

end Anneal.EquivV2
