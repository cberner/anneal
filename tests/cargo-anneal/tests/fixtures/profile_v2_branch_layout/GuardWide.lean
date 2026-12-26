-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpaceSpec
import SharedArith
import SharedHeap

namespace GuardWide
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open Anneal.InitLemmas Anneal.MirWp

-- Both space checks compute the new page length as a u64 before comparing
-- it with u32::MAX. MIR distinguishes u64 from usize even on a 64-bit target.
open Space (wide)

variable {m n : Nat}

private theorem bits (h : n < intWidthModulus .i64) :
    (BitVec.ofNat 128 n).toNat = n :=
  bv_toNat_ofNat_of_lt (Nat.lt_of_lt_of_le h (intWidthModulus_le_pow_128 .i64))

private theorem fits (h : n < intWidthModulus .i64) :
    (BitVec.ofNat 128 n).toNat < intWidthModulus .i64 :=
  Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

theorem ok (h : n < intWidthModulus .i64) :
    checkValV2 (wide n) (.int .i64 false) = true :=
  Anneal.MirSymExec.V2.ProgramExec.unsigned_ok (fits h)

theorem pair_ok (h : n < intWidthModulus .i64) :
    checkValV2 (.tuple [wide n, .bool false])
      (.tuple [.int .i64 false, .bool]) = true :=
  (bool_and_iff _ _).mpr ⟨ok h, rfl⟩

theorem add (hm : m < intWidthModulus .i64) (hn : n < intWidthModulus .i64)
    (h : m + n < intWidthModulus .i64) :
    evalBinOp .addWithOverflow (wide m) (wide n) =
      .ok (.tuple [wide (m + n), .bool false]) := by
  have step := evalBinOp_addWithOverflow_unsigned_eq .i64 (fits hm) (fits hn)
  rw [bits hm, bits hn, nat_mod_eq_of_lt h,
    decide_eq_false (Nat.not_le_of_gt h)] at step
  exact step

theorem sub (hm : m < intWidthModulus .i64) (hn : n < intWidthModulus .i64)
    (h : n ≤ m) :
    evalBinOp .subWithOverflow (wide m) (wide n) =
      .ok (.tuple [wide (m - n), .bool false]) := by
  have step := evalBinOp_subWithOverflow_unsigned_eq .i64 (fits hm) (fits hn)
  have small := Nat.lt_of_le_of_lt (Nat.sub_le m n) hm
  rw [bits hm, bits hn, ← Nat.add_sub_assoc (Nat.le_of_lt hn),
    Nat.add_comm m, Nat.add_sub_assoc h, nat_add_mod_self_left,
    nat_mod_eq_of_lt small, decide_eq_false (Nat.not_lt_of_ge h)] at step
  exact step

-- The comparison depends only on the decoded integers. Both unsigned
-- types decode the same 64 bits on this target.
theorem gt (hm : m < intWidthModulus .i64) (hn : n < intWidthModulus .i64) :
    evalBinOp .gt (wide m) (wide n) = .ok (.bool (decide (n < m))) :=
  SharedArith.gt hm hn

variable {tm : TbTypeMeta} {i : Nat} {bodyLocals : List MirTy}
  {ls : TbTrace.Slots} {ts : TbTrace.Tags} {s : StateTb} {a : Operand}
  {vs : List VTableDesc}

theorem cast {tv : TbTagVal} (hn : n < intWidthModulus .i64)
    (read : evalOperandToSlotTb bodyLocals ls ts s a =
      .ok (.int .isize false, some (Spec.word n), tv, ls₁, ts₁, s₁)) :
    evalRvalueTb tm (some i) bodyLocals ls ts s (.int .i64 false)
      (.cast .intToInt a (.int .i64 false)) vs =
      .ok (wide n, .none, ls₁, ts₁, s₁) := by
  have src : n < intWidthModulus .isize := hn
  dsimp only [evalRvalueTb]
  rw [read]
  dsimp only [Spec.word]
  rw [evalIntToIntCast_unsigned, bits hn, nat_mod_eq_of_lt src,
    nat_mod_eq_of_lt hn]
  rfl

end GuardWide
