-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsCompare

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


abbrev wideTy := MirTy.int .i64 false
abbrev wide (n : Nat) := integer .i64 n
abbrev widePair (n : Nat) := Val.tuple [wide n,.bool false]

theorem wideValid {n : Nat} (h : Fits n) : checkValV2 (wide n) wideTy = true :=
  checkVal_scalar_of_toNat_lt h.encoded

theorem wideCast {n : Nat} (h : Fits n) : evalIntToIntCast (usize n) wideTy = .ok (wide n) := by
  rw [evalIntToIntCast_unsigned,h.bits]
  rw [show Nat.mod n (intWidthModulus .isize) = n from Nat.mod_eq_of_lt
    (show n < intWidthModulus .isize from h),
    show Nat.mod n (intWidthModulus .i64) = n from Nat.mod_eq_of_lt
    (show n < intWidthModulus .i64 from h)]

theorem widen {s : StateTb} {d : Nat} {tys : List MirTy}
    {ls ls' : List LocalSlot} {ts ts' : List TbTagVal} {op : Operand} {n : Nat}
    (arg : evalOperandToSlotTb tys ls ts s op = .ok (uint,some (usize n),.none,ls',ts',s))
    (fit : Fits n) :
    evalRvalueTb {} (some d) tys ls ts s wideTy (.cast .intToInt op wideTy) [] =
      .ok (wide n,.none,ls',ts',s) := by
  dsimp only [evalRvalueTb]
  rw [arg]
  dsimp only
  rw [wideCast fit]
  rfl

theorem wideAdd {n m : Nat} (a : Fits n) (b : Fits m) (sum : Fits (n+m)) :
    evalBinOp .addWithOverflow (wide n) (wide m) = .ok (widePair (n+m)) := by
  have bound : n+m < intWidthModulus .i64 := sum
  rw [evalBinOp_addWithOverflow_unsigned_eq .i64 a.encoded b.encoded,a.bits,b.bits,
    nat_mod_eq_of_lt bound,decide_eq_false (Nat.not_le_of_lt bound)]

theorem widePairValid {n : Nat} (h : Fits n) :
    checkValV2 (widePair n) (.tuple [wideTy,.bool]) = true := by
  change (checkValV2 (wide n) wideTy && true) = true
  rw [wideValid h]
  rfl

theorem excessive {n : Nat} (h : Fits n) :
    evalBinOp .gt (wide n) (wide 4294967295) = .ok (.bool (decide (4294967295 < n))) :=
  greater h (show Fits 4294967295 by unfold Fits; decide) h (by decide)

end Insert
