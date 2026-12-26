-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Captured
public import Anneal.MirWp.TbCalls
public import Anneal.MirSymExec.V2.Program.Arithmetic
public import Anneal.NatBitwise
public import Anneal.Redb.KeyOrder
public import Anneal.Redb.Decode
public import Anneal.MirWp.TbGetter
public import Anneal.MirWp.TbReadRelease
public import Anneal.MirWp.V2StepShield
public import Trusted.Framework.Bridge

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Captured Anneal.MirWp.Borrowed

abbrev field (w : IntWidth) (v : Nat) : Val :=
  .scalar ⟨w, false, BitVec.ofNat 128 v⟩

theorem bounded {w : IntWidth} {v : Nat} (lt : v < intWidthModulus w) :
    (BitVec.ofNat 128 v).toNat = v := by
  apply bv_toNat_ofNat_of_lt
  exact Nat.lt_of_lt_of_le lt (by cases w <;> decide)

theorem field_valid {w : IntWidth} {v : Nat} (lt : v < intWidthModulus w) :
    checkValV2 (field w v) (.int w false) = true := by
  apply checkVal_scalar_of_toNat_lt
  rw [bounded lt]
  exact lt

abbrev Fits (w : IntWidth) (x : Nat) := x < intWidthModulus w
abbrev Short := Fits .i32
abbrev Long := Fits .i64
abbrev Octet := Fits .i8
abbrev parts (r i o : Nat) := [field .i32 r,field .i32 i,field .i8 o]
abbrev page (r i o : Nat) : Val := .tuple (parts r i o)
abbrev fields (r i o c n : Nat) := [page r i o,field .i128 c,field .i64 n]
abbrev pTag : TbTagVal := .seq [.none,.none,.none]

theorem shape {r i o : Nat} (hr : Short r) (hi : Short i) (ho : Octet o) :
    checkValV2 (page r i o) ty_0 = true := by
  change (checkValV2 (field .i32 r) (.int .i32 false) &&
    (checkValV2 (field .i32 i) (.int .i32 false) &&
      (checkValV2 (field .i8 o) (.int .i8 false) && true))) = true
  rw [field_valid hr,field_valid hi,field_valid ho]
  rfl

theorem header_ok {r i o c n : Nat} (hr : Short r) (hi : Short i) (ho : Octet o)
    (hc : Fits .i128 c) (hn : Long n) :
    checkValV2 (.tuple (fields r i o c n)) ty_1 = true := by
  change (checkValV2 (page r i o) ty_0 &&
    (checkValV2 (field .i128 c) (.int .i128 false) &&
      (checkValV2 (field .i64 n) (.int .i64 false) && true))) = true
  rw [shape hr hi ho,field_valid hc,field_valid hn]
  rfl

theorem scalar_checked {w : IntWidth} {v : Val} (ok : checkValV2 v (.int w false) = true) :
    ∃ n : Nat, v = field w n ∧ Fits w n := by
  have pure : checkVal v (.int w false) = true := by
    cases v with
    | scalar sv => exact ok
    | boxPtr _ l => cases l <;> cases ok
    | optionVal o => cases o <;> cases ok
    | _ => cases ok
  let ⟨bits,h,fix⟩ := checkVal_int_iff.mp pure
  have lt : Fits w bits.toNat := by
    rw [← fix,toNat_truncateBits]
    exact Nat.mod_lt _ (by cases w <;> decide)
  have same : BitVec.ofNat 128 bits.toNat = bits :=
    bitVec_eq_of_toNat_eq (bv_toNat_ofNat_of_lt bits.isLt)
  refine ⟨bits.toNat,?_,lt⟩
  unfold field
  rw [same]
  exact h

theorem three {a b c : MirTy} {vs : List Val}
    (h : checkArgsMatchV2 vs [a,b,c] = true) :
    ∃ x y z : Val, vs = [x,y,z] ∧ checkValV2 x a = true ∧ checkValV2 y b = true ∧
      checkValV2 z c = true := by
  cases vs with
  | nil => cases h
  | cons x xs =>
    change (checkValV2 x a && checkArgsMatchV2 xs [b,c]) = true at h
    have h₂ := bool_and_right h
    cases xs with
    | nil => cases h₂
    | cons y ys =>
      change (checkValV2 y b && checkArgsMatchV2 ys [c]) = true at h₂
      have h₃ := bool_and_right h₂
      cases ys with
      | nil => cases h₃
      | cons z zs =>
        change (checkValV2 z c && checkArgsMatchV2 zs []) = true at h₃
        have h₄ := bool_and_right h₃
        cases zs with
        | nil => exact ⟨x,y,z,rfl,bool_and_left h,bool_and_left h₂,bool_and_left h₃⟩
        | cons => cases h₄

theorem parts_checked {vs : List Val}
    (h : checkArgsMatchV2 vs [.int .i32 false,.int .i32 false,.int .i8 false] = true) :
    ∃ r i o, vs = parts r i o ∧ Short r ∧ Short i ∧ Octet o := by
  let ⟨x,y,z,he,hx,hy,hz⟩ := three h
  let ⟨r,h₁,hr⟩ := scalar_checked hx
  let ⟨i,h₂,hi⟩ := scalar_checked hy
  let ⟨o,h₃,ho⟩ := scalar_checked hz
  rw [he,h₁,h₂,h₃]
  exact ⟨r,i,o,rfl,hr,hi,ho⟩

private theorem as_args (vs : List Val) (ts : List MirTy) :
    checkValV2List vs ts = checkArgsMatchV2 vs ts := by
  induction vs generalizing ts with
  | nil => cases ts <;> rfl
  | cons v vs ih =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      change (checkValV2 v t && checkValV2List vs ts) =
        (checkValV2 v t && checkArgsMatchV2 vs ts)
      rw [ih]

theorem page_checked {v : Val} (h : checkValV2 v ty_0 = true) :
    ∃ r i o, v = page r i o ∧ Short r ∧ Short i ∧ Octet o := by
  cases v with
  | tuple vs =>
    change checkValV2List vs [.int .i32 false,.int .i32 false,.int .i8 false] = true at h
    rw [as_args] at h
    let ⟨r,i,o,eq,hr,hi,ho⟩ := parts_checked (vs := vs) h
    exact ⟨r,i,o,congrArg Val.tuple eq,hr,hi,ho⟩
  | boxPtr _ l => cases l <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

end Branch
