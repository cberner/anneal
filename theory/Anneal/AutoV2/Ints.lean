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
public import Anneal.AutoV2.Shim
public import Anneal.MirWp.Scalars
public import Anneal.MirWp.Reflection

public section

/-!
# Unsigned integers (`Anneal.AutoV2.Ints`)

What the operations of the semantics return for unsigned integers, stated over
`Nat`. `Anneal.AiPcc.MirBridge` has similar lemmas for Profile v1. They are
restated here because every proof that uses this library loads, replays, and
audits its imports, and that module brings an abstract domain along.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

theorem mirTy_beq_sound (a b : MirTy) (h : MirTy.beq a b = true) : a = b :=
  Anneal.MirWp.mirTy_beq_sound a b h

theorem mirTy_beq_refl (a : MirTy) : MirTy.beq a a = true :=
  Anneal.MirWp.mirTy_beq_refl a

theorem mirTy_beqList_sound (as bs : List MirTy)
    (h : MirTy.beqList as bs = true) : as = bs :=
  Anneal.MirWp.mirTy_beqList_sound as bs h

theorem toNat_uint64_ofNat_lt {n : Nat} (h : n < Nat.pow 2 64) :
    (UInt64.ofNat n).toNat = n :=
  Nat.mod_eq_of_lt h

theorem bitVec128_ofNat_toNat (b : BitVec 128) :
    BitVec.ofNat 128 b.toNat = b :=
  Anneal.MirWp.bitVec_eq_of_toNat_eq (Nat.mod_eq_of_lt b.isLt)

theorem uint64_ofNat_toNat (x : UInt64) : UInt64.ofNat x.toNat = x := by
  cases x with
  | ofBitVec bv =>
    have h : (BitVec.ofNat 64 bv.toNat).toNat = bv.toNat :=
      Nat.mod_eq_of_lt bv.isLt
    exact congrArg UInt64.ofBitVec (Anneal.MirWp.bitVec_eq_of_toNat_eq h)

theorem truncateBits_ofNat_of_lt (w : IntWidth) {n : Nat}
    (h : n < Anneal.MirWp.intWidthModulus w) :
    truncateBits w (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
  have hLe : Anneal.MirWp.intWidthModulus w ≤ Nat.pow 2 128 := by
    cases w <;> decide
  have hN : (BitVec.ofNat 128 n).toNat = n :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h hLe)
  apply Anneal.MirWp.truncateBits_of_toNat_lt
  rw [hN]
  exact h

theorem intWidth_eq_of_beq {a b : IntWidth} (h : IntWidth.beq a b = true) :
    a = b := by
  cases a <;> cases b <;> first | rfl | injection h

theorem beq_self_int (w : IntWidth) : IntWidth.beq w w = true := by
  cases w <;> rfl

theorem decodeScalar_unsigned {w : IntWidth} {b : BitVec 128}
    (h : truncateBits w b = b) :
    decodeScalar ⟨w, false, b⟩ = Int.ofNat b.toNat := by
  unfold decodeScalar
  dsimp only
  rw [h]
  rfl

theorem int_ofNat_le {a b : Nat} : Int.ofNat a ≤ Int.ofNat b ↔ a ≤ b :=
  int_ofNat_le_iff a b

theorem int_ofNat_lt {a b : Nat} : Int.ofNat a < Int.ofNat b ↔ a < b :=
  int_ofNat_le_iff (a + 1) b

theorem int_ofNat_beq (a b : Nat) :
    (Int.ofNat a == Int.ofNat b) = Nat.beq a b := by
  cases h : Nat.beq a b with
  | true =>
    have := nat_eq_of_beq h
    subst this
    exact decide_eq_true rfl
  | false =>
    cases h2 : (Int.ofNat a == Int.ofNat b) with
    | false => rfl
    | true =>
      have := Int.ofNat.inj (of_decide_eq_true h2)
      subst this
      rw [nat_beq_refl] at h
      injection h

theorem int_ofNat_decide_lt (a b : Nat) :
    decide (Int.ofNat a < Int.ofNat b) = Nat.blt a b := by
  cases h : Nat.blt a b with
  | true => exact decide_eq_true (int_ofNat_lt.mpr ((nat_blt_iff _ _).mp h))
  | false =>
    refine decide_eq_false fun hc => ?_
    rw [nat_blt_true (int_ofNat_lt.mp hc)] at h
    injection h

theorem int_ofNat_decide_le (a b : Nat) :
    decide (Int.ofNat a ≤ Int.ofNat b) = Nat.ble a b := by
  cases h : Nat.ble a b with
  | true => exact decide_eq_true (int_ofNat_le.mpr ((nat_ble_iff _ _).mp h))
  | false =>
    refine decide_eq_false fun hc => ?_
    rw [nat_ble_true (int_ofNat_le.mp hc)] at h
    injection h

section
variable {w : IntWidth} {b1 b2 : BitVec 128}

theorem evalBinOp_eq (h1 : truncateBits w b1 = b1)
    (h2 : truncateBits w b2 = b2) :
    evalBinOp .eq (.scalar ⟨w, false, b1⟩) (.scalar ⟨w, false, b2⟩) =
      .ok (.bool (Nat.beq b1.toNat b2.toNat)) := by
  change (if !(IntWidth.beq w w && true) then Except.error _
    else Except.ok (Val.bool (decodeScalar ⟨w, false, b1⟩ ==
      decodeScalar ⟨w, false, b2⟩))) = _
  rw [beq_self_int, decodeScalar_unsigned h1, decodeScalar_unsigned h2,
    int_ofNat_beq]
  rfl

theorem evalBinOp_ne (h1 : truncateBits w b1 = b1)
    (h2 : truncateBits w b2 = b2) :
    evalBinOp .ne (.scalar ⟨w, false, b1⟩) (.scalar ⟨w, false, b2⟩) =
      .ok (.bool (!Nat.beq b1.toNat b2.toNat)) := by
  change (if !(IntWidth.beq w w && true) then Except.error _
    else Except.ok (Val.bool (!(decodeScalar ⟨w, false, b1⟩ ==
      decodeScalar ⟨w, false, b2⟩)))) = _
  rw [beq_self_int, decodeScalar_unsigned h1, decodeScalar_unsigned h2,
    int_ofNat_beq]
  rfl

theorem evalBinOp_lt (h1 : truncateBits w b1 = b1)
    (h2 : truncateBits w b2 = b2) :
    evalBinOp .lt (.scalar ⟨w, false, b1⟩) (.scalar ⟨w, false, b2⟩) =
      .ok (.bool (Nat.blt b1.toNat b2.toNat)) := by
  change (if !(IntWidth.beq w w && true) then Except.error _
    else Except.ok (Val.bool (decide (decodeScalar ⟨w, false, b1⟩ <
      decodeScalar ⟨w, false, b2⟩)))) = _
  rw [beq_self_int, decodeScalar_unsigned h1, decodeScalar_unsigned h2,
    int_ofNat_decide_lt]
  rfl

theorem evalBinOp_le (h1 : truncateBits w b1 = b1)
    (h2 : truncateBits w b2 = b2) :
    evalBinOp .le (.scalar ⟨w, false, b1⟩) (.scalar ⟨w, false, b2⟩) =
      .ok (.bool (Nat.ble b1.toNat b2.toNat)) := by
  change (if !(IntWidth.beq w w && true) then Except.error _
    else Except.ok (Val.bool (decide (decodeScalar ⟨w, false, b1⟩ ≤
      decodeScalar ⟨w, false, b2⟩)))) = _
  rw [beq_self_int, decodeScalar_unsigned h1, decodeScalar_unsigned h2,
    int_ofNat_decide_le]
  rfl

theorem evalBinOp_gt (h1 : truncateBits w b1 = b1)
    (h2 : truncateBits w b2 = b2) :
    evalBinOp .gt (.scalar ⟨w, false, b1⟩) (.scalar ⟨w, false, b2⟩) =
      .ok (.bool (Nat.blt b2.toNat b1.toNat)) := by
  change (if !(IntWidth.beq w w && true) then Except.error _
    else Except.ok (Val.bool (decide (decodeScalar ⟨w, false, b2⟩ <
      decodeScalar ⟨w, false, b1⟩)))) = _
  rw [beq_self_int, decodeScalar_unsigned h1, decodeScalar_unsigned h2,
    int_ofNat_decide_lt]
  rfl

theorem evalBinOp_ge (h1 : truncateBits w b1 = b1)
    (h2 : truncateBits w b2 = b2) :
    evalBinOp .ge (.scalar ⟨w, false, b1⟩) (.scalar ⟨w, false, b2⟩) =
      .ok (.bool (Nat.ble b2.toNat b1.toNat)) := by
  change (if !(IntWidth.beq w w && true) then Except.error _
    else Except.ok (Val.bool (decide (decodeScalar ⟨w, false, b2⟩ ≤
      decodeScalar ⟨w, false, b1⟩)))) = _
  rw [beq_self_int, decodeScalar_unsigned h1, decodeScalar_unsigned h2,
    int_ofNat_decide_le]
  rfl

end

end Anneal.AutoV2
