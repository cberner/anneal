-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafReadBytes
public import LeafSlice

@[expose] public section

namespace Insert.Header

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search

/-- The size argument of redb's array conversion is exactly two. -/
abbrev bytesTy := Search.ByteArray.chunk 2
abbrev word16Ty := MirTy.int .i16 false
abbrev word16 (xs : Bytes) : Val := .scalar ⟨.i16, false, BitVec.ofNat 128 (wordValue xs)⟩
noncomputable abbrev resultTy := Search.u16ResultTy

theorem format : Search.ByteArray.Format 2 resultTy := by
  refine ⟨.inr (.inr rfl),_,_,_,rfl⟩

theorem word_bound {xs : List UInt8} (width : xs.length = 2) :
    wordValue xs < Nat.pow 2 16 := by
  have h := little_bound xs
  rw [width] at h
  exact h

private theorem exec_word {xs : List UInt8} (width : xs.length = 2) :
    execIntFromBytes .little .i16 false
      [(.array (.int .i8 false) 2, .array (xs.map byteValue))] (.int .i16 false) =
      .ok (word16 xs) := by
  have values := array_values xs
  have bound := word_bound width
  have toNat := bv_toNat_ofNat_of_lt (Nat.lt_trans bound
    (show Nat.pow 2 16 < Nat.pow 2 128 from by decide))
  have small : (BitVec.ofNat 128 (wordValue xs)).toNat <
      Anneal.MirWp.intWidthModulus .i16 := by rw [toNat]; exact bound
  dsimp only [execIntFromBytes]
  rw [values.1, values.2, width]
  dsimp only [decodeUInt]
  rw [decode_le, Anneal.MirWp.truncateBits_of_toNat_lt small]
  rfl

private theorem decode (m : MemoryState) {xs : List UInt8} (hl : xs.length = 2) :
    execCoreCallOpWithMemOutcome m (.intFromLeBytes .i16 false)
      [(bytesTy, arrayBytes xs)] (.int .i16 false) = .ok (word16 xs) m := by
  change (match execIntFromBytes .little .i16 false
      [(.array (.int .i8 false) 2, .array (xs.map byteValue))] (.int .i16 false) with
    | .ok v => CoreCallOutcome.ok v m
    | .error k => .fault k) = _
  rw [exec_word hl]

theorem word16Valid {xs : List UInt8} (len : xs.length = 2) :
    checkValV2 (word16 xs) word16Ty = true := by
  have h := word_bound len
  have small := bv_toNat_ofNat_of_lt (Nat.lt_trans h
    (show Nat.pow 2 16 < Nat.pow 2 128 from by decide))
  apply checkVal_scalar_of_toNat_lt
  rw [small]
  exact h

private theorem widen {xs : List UInt8} (len : xs.length = 2) :
    evalIntToIntCast (word16 xs) uint = .ok (usize (wordValue xs)) ∧
    checkValV2 (usize (wordValue xs)) uint = true := by
  have h := word_bound len
  have hc : wordValue xs < intWidthModulus .isize :=
    Nat.lt_trans h (show Nat.pow 2 16 < Nat.pow 2 64 from by decide)
  have small := bv_toNat_ofNat_of_lt (Nat.lt_trans h
    (show Nat.pow 2 16 < Nat.pow 2 128 from by decide))
  refine ⟨?_, ?_⟩
  · unfold word16 uint
    rw [evalIntToIntCast_unsigned, small]
    rw [show Nat.mod (wordValue xs) (intWidthModulus .i16) = wordValue xs from Nat.mod_eq_of_lt
      (show wordValue xs < intWidthModulus .i16 from h),
      show Nat.mod (wordValue xs) (intWidthModulus .isize) = wordValue xs from Nat.mod_eq_of_lt hc]
  · apply checkVal_scalar_of_toNat_lt
    rw [small]
    exact hc

theorem int_from_array (s : StateTb) (dst : Nat) {xs : Bytes} (size : xs.length = 2) :
    execCoreCallTb {} dst {} s (.intFromLeBytes .i16 false)
      [(bytesTy,arrayBytes xs)] [.none] word16Ty [] = (.ok (word16 xs) s.mem,.none,s) := by
  change (match execCoreCallOpWithMemOutcome s.mem (.intFromLeBytes .i16 false)
      [(bytesTy,arrayBytes xs)] word16Ty with
    | .fault k => (CoreCallOutcome.fault k, TbTagVal.none, s)
    | .panicked => (.panicked, .none, s)
    | .ok v m => (.ok v m, .none, {s with mem := m})) = _
  rw [decode s.mem size]

theorem cast_word {s : StateTb} {d : Nat} {tys : List MirTy}
    {ls ls' : List LocalSlot} {ts ts' : List TbTagVal} {op : Operand} {xs : Bytes}
    (arg : evalOperandToSlotTb tys ls ts s op = .ok (word16Ty, some (word16 xs), .none, ls', ts', s))
    (size : xs.length = 2) :
    evalRvalueTb {} (some d) tys ls ts s uint (.cast .intToInt op uint) [] =
      .ok (usize (wordValue xs), .none, ls', ts', s) := by
  dsimp only [evalRvalueTb]
  rw [arg]
  dsimp only
  rw [(widen size).1]
  rfl

end Insert.Header
