-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TbSteps
import Spec
import Anneal.MirSymExec.V2.Program.Arithmetic

namespace SharedArith
open Trusted.MirAst Trusted.MirSemantics
open Anneal.MirWp Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec

variable {m n : Nat}

private theorem word_nat (h : n < 18446744073709551616) :
    (BitVec.ofNat 128 n).toNat = n :=
  bv_toNat_ofNat_of_lt
    (Nat.lt_of_lt_of_le h (intWidthModulus_le_pow_128 .isize))

private theorem word_fits (h : n < 18446744073709551616) :
    (BitVec.ofNat 128 n).toNat < intWidthModulus .isize := by
  rw [word_nat h]
  exact h

theorem word_ok (h : n < 18446744073709551616) :
    checkValV2 (Spec.word n) (.int .isize false) = true :=
  unsigned_ok (word_fits h)

theorem pair_ok (h : n < 18446744073709551616) :
    checkValV2 (.tuple [Spec.word n, .bool false])
      (.tuple [.int .isize false, .bool]) = true := by
  dsimp only [checkValV2, checkValV2List]
  rw [word_ok h]
  rfl

private theorem checked_word (h : n < 18446744073709551616) :
    checked .isize n = .tuple [Spec.word n, .bool false] := by
  have hn : n < intWidthModulus .isize := h
  unfold checked scalarResult
  rw [Nat.mod_eq_of_lt hn, decide_eq_false (Nat.not_le_of_gt hn)]
  rfl

theorem mul (hm : m < 18446744073709551616) (hn : n < 18446744073709551616)
    (h : m * n < 18446744073709551616) :
    evalBinOp .mulWithOverflow (Spec.word m) (Spec.word n) =
      .ok (.tuple [Spec.word (m * n), .bool false]) := by
  have step := evalBinOp_mulWithOverflow_unsigned_eq .isize
    (word_fits hm) (word_fits hn)
  rw [word_nat hm, word_nat hn] at step
  rw [← checked_word h]
  exact step

theorem add (hm : m < 18446744073709551616) (hn : n < 18446744073709551616)
    (h : m + n < 18446744073709551616) :
    evalBinOp .addWithOverflow (Spec.word m) (Spec.word n) =
      .ok (.tuple [Spec.word (m + n), .bool false]) := by
  have step := evalBinOp_addWithOverflow_unsigned_eq .isize
    (word_fits hm) (word_fits hn)
  rw [word_nat hm, word_nat hn] at step
  rw [← checked_word h]
  exact step

theorem sub (hm : m < 18446744073709551616) (hn : n < 18446744073709551616)
    (h : n ≤ m) :
    evalBinOp .subWithOverflow (Spec.word m) (Spec.word n) =
      .ok (.tuple [Spec.word (m - n), .bool false]) := by
  have step := evalBinOp_subWithOverflow_unsigned_eq .isize
    (word_fits hm) (word_fits hn)
  have small : m - n < intWidthModulus .isize :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) hm
  have shift : m + (intWidthModulus .isize - n) =
      intWidthModulus .isize + (m - n) := by
    have bound : n ≤ intWidthModulus .isize := Nat.le_of_lt hn
    rw [← Nat.add_sub_assoc bound, Nat.add_comm m, Nat.add_sub_assoc h]
  rw [word_nat hm, word_nat hn, shift, nat_add_mod_self_left,
    nat_mod_eq_of_lt small, decide_eq_false (Nat.not_lt_of_ge h)] at step
  exact step

theorem le (hm : m < 18446744073709551616) (hn : n < 18446744073709551616) :
    evalBinOp .le (Spec.word m) (Spec.word n) =
      .ok (.bool (decide (m ≤ n))) := by
  have step := le_unsigned (word_fits hm) (word_fits hn)
  rw [word_nat hm, word_nat hn] at step
  exact step

theorem lt (hm : m < 18446744073709551616) (hn : n < 18446744073709551616) :
    evalBinOp .lt (Spec.word m) (Spec.word n) =
      .ok (.bool (decide (m < n))) := by
  have step := lt_unsigned (word_fits hm) (word_fits hn)
  rw [word_nat hm, word_nat hn] at step
  exact step

theorem ge (hm : m < 18446744073709551616) (hn : n < 18446744073709551616) :
    evalBinOp .ge (Spec.word m) (Spec.word n) =
      .ok (.bool (decide (n ≤ m))) := by
  have step := le hn hm
  unfold Spec.word at step
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.2.1] at step
  unfold Spec.word
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.2.2.2]
  exact step

theorem gt (hm : m < 18446744073709551616) (hn : n < 18446744073709551616) :
    evalBinOp .gt (Spec.word m) (Spec.word n) =
      .ok (.bool (decide (n < m))) := by
  have step := gt_unsigned (word_fits hm) (word_fits hn)
  rw [word_nat hm, word_nat hn] at step
  exact step

theorem eq (hm : m < 18446744073709551616) (hn : n < 18446744073709551616) :
    evalBinOp .eq (Spec.word m) (Spec.word n) =
      .ok (.bool (decide (m = n))) := by
  unfold Spec.word
  rw [(evalBinOp_cmp_eq .isize false _ _).1,
    decodeScalar_unsigned_of_lt (word_fits hm),
    decodeScalar_unsigned_of_lt (word_fits hn), word_nat hm, word_nat hn]
  -- Use decidable equality directly to avoid depending on `Quot.sound`.
  change Except.ok (Val.bool (decide (Int.ofNat m = Int.ofNat n))) = _
  cases h : decide (m = n) with
  | true => rw [decide_eq_true (congrArg Int.ofNat (of_decide_eq_true h))]
  | false =>
    rw [decide_eq_false (fun e => of_decide_eq_false h (Int.ofNat.inj e))]

variable {tm : TbTypeMeta} {i : Nat} {bodyLocals : List MirTy}
  {ls : TbTrace.Slots} {ts : TbTrace.Tags} {s : StateTb} {a b : Operand}
  {vs : List VTableDesc}

-- Each operand can update the locals and borrow state. The binary
-- operation adds no further effects and gives the result no tag.
theorem scalarBinary {x y : BitVec 128} {w : IntWidth}
    {sg : Bool} {op : BinOp} {ty : MirTy} {v : Val}
    (lhs : evalPrimitiveOperandTb bodyLocals ls ts s a =
      .ok (Val.scalar ⟨w, sg, x⟩, ls₁, ts₁, s₁))
    (rhs : evalPrimitiveOperandTb bodyLocals ls₁ ts₁ s₁ b =
      .ok (Val.scalar ⟨w, sg, y⟩, ls₂, ts₂, s₂))
    (result : evalBinOp op (Val.scalar ⟨w, sg, x⟩) (Val.scalar ⟨w, sg, y⟩) = .ok v) :
    evalRvalueTb tm (some i) bodyLocals ls ts s ty (.binaryOp op a b) vs =
      .ok (v, .none, ls₂, ts₂, s₂) := by
  rw [evalRvalueTb]
  · simp only [lhs, rhs, result]
  · -- Pointer offsets take a separate branch and cannot succeed on scalars.
    intro h
    subst op
    cases w <;> cases sg <;> cases result

theorem binary {op : BinOp} {ty : MirTy} {v : Val}
    (lhs : evalPrimitiveOperandTb bodyLocals ls ts s a =
      .ok (Spec.word m, ls₁, ts₁, s₁))
    (rhs : evalPrimitiveOperandTb bodyLocals ls₁ ts₁ s₁ b =
      .ok (Spec.word n, ls₂, ts₂, s₂))
    (result : evalBinOp op (Spec.word m) (Spec.word n) = .ok v) :
    evalRvalueTb tm (some i) bodyLocals ls ts s ty (.binaryOp op a b) vs =
      .ok (v, .none, ls₂, ts₂, s₂) :=
  scalarBinary lhs rhs result

-- An integer cast checks the operand's source type, so retain it in
-- the operand result until the cast has consumed it.
private theorem cast_word {w : IntWidth} {tv : TbTagVal}
    (hn : n < intWidthModulus w) (hw : n < 18446744073709551616)
    (read : evalOperandToSlotTb bodyLocals ls ts s a =
      .ok (.int w false, some (.scalar ⟨w, false, BitVec.ofNat 128 n⟩),
        tv, ls₁, ts₁, s₁)) :
    evalRvalueTb tm (some i) bodyLocals ls ts s (.int .isize false)
      (.cast .intToInt a (.int .isize false)) vs =
      .ok (Spec.word n, .none, ls₁, ts₁, s₁) := by
  have dst : n < intWidthModulus .isize := hw
  dsimp only [evalRvalueTb]
  rw [read]
  dsimp only
  rw [evalIntToIntCast_unsigned, word_nat hw, nat_mod_eq_of_lt hn,
    nat_mod_eq_of_lt dst]
  rfl

theorem cast_u16 {tv : TbTagVal} (hn : n < 65536)
    (read : evalOperandToSlotTb bodyLocals ls ts s a =
      .ok (.int .i16 false, some (.scalar ⟨.i16, false, BitVec.ofNat 128 n⟩),
        tv, ls₁, ts₁, s₁)) :
    evalRvalueTb tm (some i) bodyLocals ls ts s (.int .isize false)
      (.cast .intToInt a (.int .isize false)) vs =
      .ok (Spec.word n, .none, ls₁, ts₁, s₁) :=
  cast_word (w := .i16) hn (Nat.lt_of_lt_of_le hn (by decide)) read

theorem cast_u32 {tv : TbTagVal} (hn : n < 4294967296)
    (read : evalOperandToSlotTb bodyLocals ls ts s a =
      .ok (.int .i32 false, some (.scalar ⟨.i32, false, BitVec.ofNat 128 n⟩),
        tv, ls₁, ts₁, s₁)) :
    evalRvalueTb tm (some i) bodyLocals ls ts s (.int .isize false)
      (.cast .intToInt a (.int .isize false)) vs =
      .ok (Spec.word n, .none, ls₁, ts₁, s₁) :=
  cast_word (w := .i32) hn (Nat.lt_of_lt_of_le hn (by decide)) read

end SharedArith
