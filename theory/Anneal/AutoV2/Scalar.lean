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
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.MirWp.Scalars
public import Anneal.AutoV2.Region
public import Anneal.AutoV2.Buffer
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Args

public section

/-!
# Scalar operations (`Anneal.AutoV2.Scalar`)

`binTy` gives the result type of a binary operation on well-typed operands, and
`binop_ok` shows that the operation succeeds. Division and remainder also need a
divisor that is not zero. `testRange` records what a comparison with a constant
says about its left operand.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Two integer types are the same. -/
@[expose] noncomputable def sameInt (tl tr : MirTy) : Bool :=
  match asInt tl, asInt tr with
  | some (w, s), some (w', s') => IntWidth.beq w w' && (s == s')
  | _, _ => false

/-- Result type of a binary operation that succeeds on every pair of values of
types `tl` and `tr`. -/
@[expose] noncomputable def binTy (op : BinOp) (tl tr : MirTy) :
    Option MirTy :=
  match op with
  | .eq | .ne | .lt | .le | .gt | .ge =>
    if sameInt tl tr || (isBoolTy tl && isBoolTy tr) then some .bool else none
  | .bitAnd | .bitOr | .bitXor =>
    if sameInt tl tr || (isBoolTy tl && isBoolTy tr) then some tl else none
  | .add | .sub | .mul => if sameInt tl tr then some tl else none
  | .shl | .shr =>
    if (asInt tl).isSome && (asInt tr).isSome then some tl else none
  | _ => none

theorem sameInt_inv {tl tr : MirTy} (h : sameInt tl tr = true) :
    ∃ w s, tl = .int w s ∧ tr = .int w s := by
  unfold sameInt at h
  cases h1 : asInt tl with
  | none => rw [h1] at h; injection h
  | some p =>
    cases h2 : asInt tr with
    | none => rw [h1, h2] at h; injection h
    | some q =>
      exact match p, q, h1, h2 with
      | (w, s), (w', s'), h1, h2 => by
        rw [h1, h2] at h
        have h3 := intWidth_eq_of_beq (bool_and_left h)
        have h4 : s = s' := eq_of_beq (bool_and_right h)
        subst h3
        subst h4
        exact ⟨w, s, asInt_eq h1, asInt_eq h2⟩

theorem check_trunc (w : IntWidth) (s : Bool) (x : BitVec 128) :
    checkValV2 (.scalar ⟨w, s, truncateBits w x⟩) (.int w s) = true :=
  checkValV2_int rfl rfl (Anneal.MirWp.scalarWf_truncateBits w s x)

theorem beq_self_width (w : IntWidth) : IntWidth.beq w w = true := by
  cases w <;> rfl

theorem guard_same (w : IntWidth) (s : Bool) :
    (!(IntWidth.beq w w && (s == s))) = false := by
  rw [beq_self_width, beq_self_eq_true]
  rfl

/-- Wrapping arithmetic succeeds. -/
theorem arith_ok (op : BinOp) (hop : op = .add ∨ op = .sub ∨ op = .mul)
    (w : IntWidth) (s : Bool) (l r : Int) :
    ∃ v, evalArithOp op w s l r = .ok v ∧
      checkValV2 v (.int w s) = true := by
  have hMain : ∀ (res : Int),
      (match truncateScalar w s res with
        | .error k => Except.error k
        | .ok (val, lossy) =>
          if ((if s then
                decide (res < Neg.neg (HPow.hPow (2 : Int) 127)) ||
                  decide (res ≥ HPow.hPow (2 : Int) 127)
              else decide (res < 0) ||
                decide (res ≥ HPow.hPow (2 : Int) 128)) || lossy) &&
              false then Except.error FaultKind.undefined
          else Except.ok (Val.scalar val)) =
        Except.ok (Val.scalar (match truncateScalar w s res with
          | .ok (val, _) => val
          | .error _ => ⟨w, s, 0⟩)) ∧
      checkValV2 (.scalar (match truncateScalar w s res with
        | .ok (val, _) => val
        | .error _ => ⟨w, s, 0⟩)) (.int w s) = true := by
    intro res
    exact match Anneal.MirWp.truncateScalar_ok w s res with
    | ⟨sv, lossy, h1, h2, h3, h4⟩ => by
      rw [h1]
      refine ⟨?_, checkValV2_int h2 h3 h4⟩
      dsimp only
      rw [Bool.and_false]
      rfl
  induction hop with
  | inl h =>
    subst h
    refine ⟨_, ?_, (hMain (l + r)).2⟩
    refine Eq.trans ?_ (hMain (l + r)).1
    unfold evalArithOp
    cases s <;> rfl
  | inr h =>
    induction h with
    | inl h =>
      subst h
      refine ⟨_, ?_, (hMain (l - r)).2⟩
      refine Eq.trans ?_ (hMain (l - r)).1
      unfold evalArithOp
      cases s <;> rfl
    | inr h =>
      subst h
      refine ⟨_, ?_, (hMain (l * r)).2⟩
      refine Eq.trans ?_ (hMain (l * r)).1
      unfold evalArithOp
      cases s <;> rfl

/-- Unsigned division and remainder by a divisor that is not zero. -/
theorem divRem_ok {op : BinOp} (hop : op = .div ∨ op = .rem) {w : IntWidth}
    {b1 b2 : BitVec 128} (h2 : truncateBits w b2 = b2)
    (hp : 0 < b2.toNat) :
    ∃ v, evalBinOp op (.scalar ⟨w, false, b1⟩) (.scalar ⟨w, false, b2⟩) =
        .ok v ∧ checkValV2 v (.int w false) = true := by
  have hNe : (decodeScalar ⟨w, false, b2⟩ == 0) = false := by
    rw [decodeScalar_unsigned h2]
    refine (int_ofNat_beq b2.toNat 0).trans ?_
    cases hb : Nat.beq b2.toNat 0 with
    | false => rfl
    | true =>
      rw [nat_eq_of_beq hb] at hp
      exact absurd hp (Nat.lt_irrefl 0)
  have hGo : ∀ res : Int, ∃ v,
      (match truncateScalar w false res with
        | .error k => Except.error k
        | .ok (val, lossy) =>
          if ((decide (res < 0) ||
              decide (res ≥ HPow.hPow (2 : Int) 128)) || lossy) && false then
            Except.error FaultKind.undefined
          else .ok (Val.scalar val)) = .ok v ∧
        checkValV2 v (.int w false) = true := by
    intro res
    exact match Anneal.MirWp.truncateScalar_ok w false res with
    | ⟨sv, lossy, h1, h2, h3, h4⟩ => by
      rw [h1]
      refine ⟨_, ?_, checkValV2_int h2 h3 h4⟩
      dsimp only
      rw [Bool.and_false]
      rfl
  induction hop with
  | inl h =>
    subst h
    exact match hGo (intTdiv (decodeScalar ⟨w, false, b1⟩)
      (decodeScalar ⟨w, false, b2⟩)) with
    | ⟨v, hv, hc⟩ => by
      refine ⟨v, Eq.trans ?_ hv, hc⟩
      change (if !(IntWidth.beq w w && true) then _
        else if true && (decodeScalar ⟨w, false, b2⟩ == 0) then _ else _) = _
      rw [beq_self_int, hNe]
      rfl
  | inr h =>
    subst h
    exact match hGo (intTmod (decodeScalar ⟨w, false, b1⟩)
      (decodeScalar ⟨w, false, b2⟩)) with
    | ⟨v, hv, hc⟩ => by
      refine ⟨v, Eq.trans ?_ hv, hc⟩
      change (if !(IntWidth.beq w w && true) then _
        else if true && (decodeScalar ⟨w, false, b2⟩ == 0) then _ else _) = _
      rw [beq_self_int, hNe]
      rfl

/-- A shift masks its amount and succeeds. -/
theorem shift_ok (op : BinOp) (hop : op = .shl ∨ op = .shr) (w : IntWidth)
    (s : Bool) (l r : Int) :
    ∃ v, evalShiftOp op w s l r = .ok v ∧
      checkValV2 v (.int w s) = true := by
  induction hop with
  | inl h =>
    subst h
    exact match Anneal.MirWp.truncateScalar_ok w s (intShiftLeft l
        (intEmod r (Int.ofNat w.bitWidth)).toNat) with
    | ⟨sv, lossy, h1, h2, h3, h4⟩ => by
      refine ⟨.scalar sv, ?_, checkValV2_int h2 h3 h4⟩
      unfold evalShiftOp
      dsimp only
      rw [h1]
      dsimp only
      rw [show BinOp.isUnchecked .shl = false from rfl, Bool.and_false]
      rfl
  | inr h =>
    subst h
    exact match Anneal.MirWp.truncateScalar_ok w s (intShiftRight l
        (intEmod r (Int.ofNat w.bitWidth)).toNat) with
    | ⟨sv, lossy, h1, h2, h3, h4⟩ => by
      refine ⟨.scalar sv, ?_, checkValV2_int h2 h3 h4⟩
      unfold evalShiftOp
      dsimp only
      rw [h1]
      dsimp only
      rw [show BinOp.isUnchecked .shr = false from rfl, Bool.and_false]
      rfl

theorem binTy_sameInt {op : BinOp} {w : IntWidth} {s : Bool} {t : MirTy}
    (h : binTy op (.int w s) (.int w s) = some t) :
    ((op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge) ∧
        t = .bool) ∨
      ((op = .bitAnd ∨ op = .bitOr ∨ op = .bitXor) ∧ t = .int w s) ∨
      ((op = .add ∨ op = .sub ∨ op = .mul) ∧ t = .int w s) ∨
      ((op = .shl ∨ op = .shr) ∧ t = .int w s) := by
  have hS : sameInt (.int w s) (.int w s) = true := by
    change (IntWidth.beq w w && (s == s)) = true
    rw [beq_self_width, beq_self_eq_true]
    rfl
  unfold binTy at h
  rw [hS] at h
  cases op with
  | eq => injection h with h; exact .inl ⟨.inl rfl, h.symm⟩
  | ne => injection h with h; exact .inl ⟨.inr (.inl rfl), h.symm⟩
  | lt => injection h with h; exact .inl ⟨.inr (.inr (.inl rfl)), h.symm⟩
  | le =>
    injection h with h
    exact .inl ⟨.inr (.inr (.inr (.inl rfl))), h.symm⟩
  | gt =>
    injection h with h
    exact .inl ⟨.inr (.inr (.inr (.inr (.inl rfl)))), h.symm⟩
  | ge =>
    injection h with h
    exact .inl ⟨.inr (.inr (.inr (.inr (.inr rfl)))), h.symm⟩
  | bitAnd => injection h with h; exact .inr (.inl ⟨.inl rfl, h.symm⟩)
  | bitOr => injection h with h; exact .inr (.inl ⟨.inr (.inl rfl), h.symm⟩)
  | bitXor => injection h with h; exact .inr (.inl ⟨.inr (.inr rfl), h.symm⟩)
  | add => injection h with h; exact .inr (.inr (.inl ⟨.inl rfl, h.symm⟩))
  | sub =>
    injection h with h
    exact .inr (.inr (.inl ⟨.inr (.inl rfl), h.symm⟩))
  | mul =>
    injection h with h
    exact .inr (.inr (.inl ⟨.inr (.inr rfl), h.symm⟩))
  | shl => injection h with h; exact .inr (.inr (.inr ⟨.inl rfl, h.symm⟩))
  | shr => injection h with h; exact .inr (.inr (.inr ⟨.inr rfl, h.symm⟩))
  | _ => injection h

theorem int_cmp_ok {op : BinOp} (w : IntWidth) (s : Bool) (b1 b2 : BitVec 128)
    (h : op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge) :
    ∃ b, evalBinOp op (.scalar ⟨w, s, b1⟩) (.scalar ⟨w, s, b2⟩) =
      .ok (.bool b) := by
  have hg := guard_same w s
  induction h with
  | inl h =>
    subst h
    exact ⟨_, by unfold evalBinOp; dsimp only; rw [hg]; rfl⟩
  | inr h =>
    induction h with
    | inl h =>
      subst h
      exact ⟨_, by unfold evalBinOp; dsimp only; rw [hg]; rfl⟩
    | inr h =>
      induction h with
      | inl h =>
        subst h
        exact ⟨_, by unfold evalBinOp; dsimp only; rw [hg]; rfl⟩
      | inr h =>
        induction h with
        | inl h =>
          subst h
          exact ⟨_, by unfold evalBinOp; dsimp only; rw [hg]; rfl⟩
        | inr h =>
          induction h with
          | inl h =>
            subst h
            exact ⟨_, by unfold evalBinOp; dsimp only; rw [hg]; rfl⟩
          | inr h =>
            subst h
            exact ⟨_, by unfold evalBinOp; dsimp only; rw [hg]; rfl⟩

theorem int_bit_ok {op : BinOp} (w : IntWidth) (s : Bool) (b1 b2 : BitVec 128)
    (h : op = .bitAnd ∨ op = .bitOr ∨ op = .bitXor) :
    ∃ x, evalBinOp op (.scalar ⟨w, s, b1⟩) (.scalar ⟨w, s, b2⟩) =
      .ok (.scalar ⟨w, s, truncateBits w x⟩) := by
  have hg := guard_same w s
  induction h with
  | inl h =>
    subst h
    exact ⟨_, by unfold evalBinOp; dsimp only; rw [hg]; rfl⟩
  | inr h =>
    induction h with
    | inl h =>
      subst h
      exact ⟨_, by unfold evalBinOp; dsimp only; rw [hg]; rfl⟩
    | inr h =>
      subst h
      exact ⟨_, by unfold evalBinOp; dsimp only; rw [hg]; rfl⟩

theorem int_arith_eq {op : BinOp} (w : IntWidth) (s : Bool)
    (b1 b2 : BitVec 128) (h : op = .add ∨ op = .sub ∨ op = .mul) :
    evalBinOp op (.scalar ⟨w, s, b1⟩) (.scalar ⟨w, s, b2⟩) =
      evalArithOp op w s (decodeScalar ⟨w, s, b1⟩)
        (decodeScalar ⟨w, s, b2⟩) := by
  have hg := guard_same w s
  induction h with
  | inl h => subst h; unfold evalBinOp; dsimp only; rw [hg]; rfl
  | inr h =>
    induction h with
    | inl h => subst h; unfold evalBinOp; dsimp only; rw [hg]; rfl
    | inr h => subst h; unfold evalBinOp; dsimp only; rw [hg]; rfl

theorem bool_binop_ok {op : BinOp} {t : MirTy} (b1 b2 : Bool)
    (h : binTy op .bool .bool = some t) :
    ∃ b, evalBinOp op (.bool b1) (.bool b2) = .ok (.bool b) ∧ t = .bool := by
  cases op <;> first
    | (injection h with h
       subst h
       exact ⟨_, rfl, rfl⟩)
    | injection h

theorem binTy_cases {op : BinOp} {tl tr t : MirTy}
    (h : binTy op tl tr = some t) :
    sameInt tl tr = true ∨ (tl = .bool ∧ tr = .bool) ∨
      ((op = .shl ∨ op = .shr) ∧ t = tl ∧ (asInt tl).isSome = true ∧
        (asInt tr).isSome = true) := by
  have hOr : ∀ {x : MirTy}, (if sameInt tl tr || (isBoolTy tl && isBoolTy tr)
      then some x else none) = some t →
      sameInt tl tr = true ∨ (tl = .bool ∧ tr = .bool) := by
    intro x h
    cases h1 : sameInt tl tr with
    | true => exact .inl rfl
    | false =>
      rw [h1] at h
      cases h2 : (isBoolTy tl && isBoolTy tr) with
      | false => rw [h2] at h; injection h
      | true =>
        exact .inr ⟨isBoolTy_eq (bool_and_left h2),
          isBoolTy_eq (bool_and_right h2)⟩
  have hLift : (sameInt tl tr = true ∨ (tl = .bool ∧ tr = .bool)) →
      sameInt tl tr = true ∨ (tl = .bool ∧ tr = .bool) ∨
        ((op = .shl ∨ op = .shr) ∧ t = tl ∧ (asInt tl).isSome = true ∧
          (asInt tr).isSome = true) := fun h => by
    induction h with
    | inl h => exact .inl h
    | inr h => exact .inr (.inl h)
  have hSh : (if (asInt tl).isSome && (asInt tr).isSome then some tl
      else none) = some t → t = tl ∧ (asInt tl).isSome = true ∧
        (asInt tr).isSome = true := by
    intro h
    cases h1 : ((asInt tl).isSome && (asInt tr).isSome) with
    | false => rw [h1] at h; injection h
    | true =>
      rw [h1] at h
      injection h with h
      exact ⟨h.symm, bool_and_left h1, bool_and_right h1⟩
  have hAr : (if sameInt tl tr then some tl else none) = some t →
      sameInt tl tr = true := by
    intro h
    cases h1 : sameInt tl tr with
    | true => rfl
    | false => rw [h1] at h; injection h
  cases op with
  | eq => exact hLift (hOr h)
  | ne => exact hLift (hOr h)
  | lt => exact hLift (hOr h)
  | le => exact hLift (hOr h)
  | gt => exact hLift (hOr h)
  | ge => exact hLift (hOr h)
  | bitAnd => exact hLift (hOr h)
  | bitOr => exact hLift (hOr h)
  | bitXor => exact hLift (hOr h)
  | add => exact .inl (hAr h)
  | sub => exact .inl (hAr h)
  | mul => exact .inl (hAr h)
  | shl => exact .inr (.inr ⟨.inl rfl, hSh h⟩)
  | shr => exact .inr (.inr ⟨.inr rfl, hSh h⟩)
  | _ => injection h

theorem isSome_inv {ty : MirTy} (h : (asInt ty).isSome = true) :
    ∃ w s, ty = .int w s := by
  cases h1 : asInt ty with
  | none => rw [h1] at h; injection h
  | some p =>
    exact match p, h1 with
    | (w, s), h1 => by exact ⟨w, s, asInt_eq h1⟩

/-- A binary operation that `binTy` admits succeeds with a value of its result
type. -/
theorem binop_ok {op : BinOp} {tl tr t : MirTy} {vl vr : Val}
    (h : binTy op tl tr = some t) (hl : checkValV2 vl tl = true)
    (hr : checkValV2 vr tr = true) :
    ∃ v, evalBinOp op vl vr = .ok v ∧ checkValV2 v t = true := by
  have hShift : ∀ (w w' : IntWidth) (s s' : Bool) (b1 b2 : BitVec 128),
      (op = .shl ∨ op = .shr) →
      ∃ v, evalBinOp op (.scalar ⟨w, s, b1⟩) (.scalar ⟨w', s', b2⟩) = .ok v ∧
        checkValV2 v (.int w s) = true := by
    intro w w' s s' b1 b2 ho
    exact match shift_ok op ho w s (decodeScalar ⟨w, s, b1⟩)
        (decodeScalar ⟨w', s', b2⟩) with
    | ⟨v, h1, h2⟩ => by
      refine ⟨v, ?_, h2⟩
      refine Eq.trans ?_ h1
      induction ho with
      | inl h => subst h; rfl
      | inr h => subst h; rfl
  induction binTy_cases h with
  | inl hI =>
    exact match sameInt_inv hI with
    | ⟨w, s, h1, h2⟩ => by
      subst h1
      subst h2
      exact match int_check_inv hl, int_check_inv hr with
      | ⟨b1, hv1, _⟩, ⟨b2, hv2, _⟩ => by
        subst hv1
        subst hv2
        induction binTy_sameInt h with
        | inl hc =>
          exact match int_cmp_ok w s b1 b2 hc.1 with
          | ⟨b, hb⟩ => by rw [hc.2]; exact ⟨_, hb, rfl⟩
        | inr h' =>
          induction h' with
          | inl hb =>
            exact match int_bit_ok w s b1 b2 hb.1 with
            | ⟨x, hx⟩ => by rw [hb.2]; exact ⟨_, hx, check_trunc w s x⟩
          | inr h' =>
            induction h' with
            | inl ha =>
              rw [ha.2, int_arith_eq w s b1 b2 ha.1]
              exact arith_ok op ha.1 w s _ _
            | inr hs => rw [hs.2]; exact hShift w w s s b1 b2 hs.1
  | inr h' =>
    induction h' with
    | inl hB =>
      exact match hB with
      | ⟨h1, h2⟩ => by
        subst h1
        subst h2
        exact match bool_check_inv hl, bool_check_inv hr with
        | ⟨b1, hv1⟩, ⟨b2, hv2⟩ => by
          subst hv1
          subst hv2
          exact match bool_binop_ok b1 b2 h with
          | ⟨b, hb, ht⟩ => by rw [ht]; exact ⟨_, hb, rfl⟩
    | inr hS =>
      exact match hS with
      | ⟨ho, ht, h1, h2⟩ => by
        exact match isSome_inv h1, isSome_inv h2 with
        | ⟨w, s, h3⟩, ⟨w', s', h4⟩ => by
          subst h3
          subst h4
          subst ht
          exact match int_check_inv hl, int_check_inv hr with
          | ⟨b1, hv1, _⟩, ⟨b2, hv2, _⟩ => by
            subst hv1
            subst hv2
            exact hShift w w' s s' b1 b2 ho

end Anneal.AutoV2
