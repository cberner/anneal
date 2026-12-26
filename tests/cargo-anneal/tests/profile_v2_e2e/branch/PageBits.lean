-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PageIds
public import Anneal.MirWp.TbCalls
public import Anneal.MirSymExec.V2.Program.Arithmetic
public import Anneal.Redb.KeyOrder
public import Anneal.Redb.Decode
public import Anneal.NatBitwise

@[expose] public section

/-!
Decode redb's packed page numbers, including noncanonical inputs.
Reserved bits are discarded and the index loses one bit per order.
The encoding is observed only through its decoded three fields.
-/

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Captured

abbrev pgOrder (n : Nat) := Nat.div n 576460752303423488
abbrev pgMask (n : Nat) := Nat.div 1048575 (Nat.pow 2 (pgOrder n))
abbrev pgIndex (n : Nat) := Nat.mod n (pgMask n + 1)
abbrev pgRegion (n : Nat) := Nat.mod (Nat.div n 1048576) 1048576

theorem pg_order {n : Nat} (small : n < Nat.pow 2 64) : pgOrder n < 32 :=
  nat_div_lt_of_lt_mul small

theorem mask_le (n : Nat) : pgMask n ≤ 1048575 :=
  nat_div_le_self _ _

theorem index_lt (n : Nat) : pgIndex n < 1048576 :=
  Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos _)) (Nat.succ_le_succ (mask_le n))

theorem region_lt (n : Nat) : pgRegion n < 1048576 :=
  Nat.mod_lt _ (by decide)

private theorem lowPower (o : Nat) :
    Nat.div 1048575 (Nat.pow 2 o) = Nat.pow 2 (20 - o) - 1 := by
  cases Nat.lt_or_ge 20 o with
  | inl hi =>
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hi)]
    exact nat_div_eq_of_lt (Nat.lt_of_lt_of_le (show 1048575 < Nat.pow 2 20 by decide)
      (nat_two_pow_le_of_le (Nat.le_of_lt hi)))
  | inr lo =>
    have eq : Nat.pow 2 (20 - o) * Nat.pow 2 o = 1048576 := by
      rw [← nat_pow_add, Nat.sub_add_cancel lo]
    have pos := nat_two_pow_pos (20 - o)
    apply Nat.div_eq_of_lt_le
    · have lt := Nat.mul_lt_mul_of_pos_right (Nat.sub_lt pos (Nat.zero_lt_succ 0))
        (nat_two_pow_pos o)
      rw [eq] at lt
      exact Nat.le_of_lt_succ lt
    · rw [Nat.sub_add_cancel pos, eq]
      decide

theorem mask_index (n : Nat) : Nat.land n (pgMask n) = pgIndex n := by
  unfold pgIndex pgMask
  rw [lowPower, Nat.sub_add_cancel (nat_two_pow_pos _)]
  exact Anneal.NatBitwise.land_two_pow_sub_one_eq_mod n _

theorem mask_region (n : Nat) : Nat.land (Nat.div n 1048576) 1048575 = pgRegion n :=
  Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ 20

abbrev field (w : IntWidth) (v : Nat) : Val :=
  .scalar ⟨w, false, BitVec.ofNat 128 v⟩

abbrev code (n : Nat) : Val :=
  .tuple [field .i32 (pgRegion n), field .i32 (pgIndex n), field .i8 (pgOrder n)]

abbrev number (xs : Bytes) := code (littleEndian xs)

def represents (p : PageNo) (v : Val) : Prop :=
  ∃ r i o : Nat, r < 1048576 ∧ o < 32 ∧ i < Nat.div 1048575 (Nat.pow 2 o) + 1 ∧
    p = o * 576460752303423488 + r * 1048576 + i ∧
    v = .tuple [field .i32 r, field .i32 i, field .i8 o]

theorem decode {xs : Bytes} (size : xs.length = 8) :
    represents (pageNumber (littleEndian xs)) (number xs) :=
  ⟨_,_,_,region_lt _,pg_order (u64_bound size), Nat.mod_lt _ (Nat.succ_pos _), rfl,rfl⟩

theorem bounded {w : IntWidth} {v : Nat} (lt : v < intWidthModulus w) :
    (BitVec.ofNat 128 v).toNat = v := by
  apply bv_toNat_ofNat_of_lt
  exact Nat.lt_of_lt_of_le lt (by cases w <;> decide)

theorem field_valid {w : IntWidth} {v : Nat} (lt : v < intWidthModulus w) :
    checkValV2 (field w v) (.int w false) = true := by
  apply checkVal_scalar_of_toNat_lt
  rw [bounded lt]
  exact lt

theorem reg_ok (n : Nat) : pgRegion n < intWidthModulus .i32 :=
  Nat.lt_trans (region_lt n) (by decide)

theorem index_ok (n : Nat) : pgIndex n < intWidthModulus .i32 :=
  Nat.lt_trans (index_lt n) (by decide)

theorem order_ok {n : Nat} (small : n < Nat.pow 2 64) :
    pgOrder n < intWidthModulus .i8 := Nat.lt_trans (pg_order small) (by decide)

theorem code_ok {n : Nat} (small : n < Nat.pow 2 64) : checkValV2 (code n) pageTy = true := by
  change (checkValV2 (field .i32 (pgRegion n)) (.int .i32 false) &&
    (checkValV2 (field .i32 (pgIndex n)) (.int .i32 false) &&
      (checkValV2 (field .i8 (pgOrder n)) (.int .i8 false) && true))) = true
  rw [field_valid (reg_ok n), field_valid (index_ok n), field_valid (order_ok small)]
  rfl

theorem valid {xs : Bytes} (size : xs.length = 8) : checkValV2 (number xs) pageTy = true :=
  code_ok (u64_bound size)

end Branch
