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
public import InsMemory
public import Anneal.Redb.Extents

@[expose] public section

namespace Insert.Number

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Branch (pageImplTy pageRef address page_range)
open Anneal.MirSymExec.V2.ProgramExec (unsigned_ok)

abbrev region (pg : PageNo) := Nat.mod (Nat.div pg 1048576) 1048576
abbrev index (pg : PageNo) := Nat.mod pg 1048576
abbrev value (pg : PageNo) :=
  Val.tuple [integer .i32 (region pg),integer .i32 (index pg),integer .i8 (pageOrder pg)]

private theorem word_valid {n : Nat} (bound : n < 1048576) :
    checkValV2 (integer .i32 n) (.int .i32 false) = true := by
  apply unsigned_ok
  rw [bv_toNat_ofNat_of_lt (Nat.lt_trans bound (by decide))]
  exact Nat.lt_trans bound (by decide)

theorem order_valid {pg : PageNo} (bound : pageOrder pg ≤ 20) :
    checkValV2 (integer .i8 (pageOrder pg)) (.int .i8 false) = true := by
  apply unsigned_ok
  rw [bv_toNat_ofNat_of_lt (Nat.lt_of_le_of_lt bound (by decide))]
  exact Nat.lt_of_le_of_lt bound (by decide)

theorem valid {pg : PageNo} (bound : pageOrder pg ≤ 20) :
    checkValV2 (value pg) ty_6 = true := by
  change (checkValV2 (integer .i32 (region pg)) (.int .i32 false) &&
    (checkValV2 (integer .i32 (index pg)) (.int .i32 false) &&
      (checkValV2 (integer .i8 (pageOrder pg)) (.int .i8 false) && true))) = true
  rw [word_valid (n := region pg) (nat_mod_lt _ (by decide)),
    word_valid (n := index pg) (nat_mod_lt _ (by decide)),order_valid bound]
  rfl

/-- PageImpl's second field is a twelve-byte PageNumber, aligned to four
bytes within an eight-aligned allocation. The high three bytes are padding. -/
structure Stored (m : MemoryState) (aid : Nat) (off : UInt64) (pg : PageNo) : Prop where
  order : pageOrder pg ≤ 20
  backing : ∃ a, SharedBorrow.InMemory m aid off.toNat 32 3 a ∧ Fits a.bytes.length ∧
    decodeValV2 .little ty_6 ((a.bytes.drop (startByte off 2)).take 12) = .ok (some (value pg)) ∧
    tbValBytesProvOk ((a.bytes.drop (startByte off 2)).take 12) (value pg) ty_6 = true

variable {m : MemoryState} {s : StateTb} {aid pg : Nat} {off : UInt64} {tv : TbTagVal}

private theorem aligned {a : Allocation} (h : isAligned a off.toNat 3 = true) :
    isAligned a (startByte off 2) 2 = true := by
  have align : 3 ≤ a.alignLog2 := Nat.le_of_ble_eq_true (bool_and_left h)
  have rel : Nat.mod off.toNat 8 = 0 := nat_eq_of_beq (bool_and_right h)
  have rel' : Nat.mod off.toNat 4 = 0 := by
    rw [← nat_mod_mod_of_dvd (b := 8) (by decide),rel]
  have loc : Nat.mod (startByte off 2) 4 = 0 := by
    rw [show Nat.mod (startByte off 2) 4 = Nat.mod off.toNat 4 from
      Nat.add_mul_mod_self_left off.toNat 4 4]
    exact rel'
  exact (bool_and_iff _ _).mpr ⟨nat_ble_true (Nat.le_trans (by decide) align),
    by change Nat.beq (Nat.mod (startByte off 2) 4) 0 = true; rw [loc]; rfl⟩

theorem high (off : UInt64) : startByte off 2 + 12 ≤ off.toNat + 32 := by
  unfold startByte
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (by decide) _

theorem Stored.load (h : Stored m aid off pg) :
    loadIndirectV2 m ty_6 ⟨aid,startByte off 2⟩ = .ok (some (value pg)) := by
  let ⟨a,base,_,decoded,_⟩ := h.backing
  have readOk := readBytes_ok_of_alloc (place := ⟨aid,startByte off 2⟩) (size := 12)
    base.find base.live (nat_ble_true (Nat.le_trans (high off) base.bound)) (aligned base.aligned)
  unfold loadIndirectV2
  rw [show layoutOfTyV2 ty_6 = some ⟨12,2⟩ from rfl]
  dsimp only
  rw [readOk]
  exact decoded

theorem Stored.read (h : Stored m aid off pg) (ls : List LocalSlot) :
    readField m aid off 2 12 ty_6 ls 32 = .ok (ty_6,some (value pg),ls,m) := by
  let ⟨a,base,limit,_⟩ := h.backing
  have small : Fits (startByte off 2) := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (high off) base.bound)) limit
  have bound : isInBounds a off.toNat 32 = true := nat_ble_true base.bound
  unfold readField
  rw [base.find]
  dsimp only
  rw [base.aligned,base.live,bound,nat_blt_true small,h.load]
  rfl

end Insert.Number
