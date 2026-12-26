-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PageSteps
public import Anneal.MirWp.TbGetter
public import Anneal.MirWp.TbReadRelease
public import Anneal.MirWp.V2StepShield
public import Trusted.Framework.Bridge

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Captured Anneal.MirWp.Borrowed

private theorem byte_checked {v : Val} (ok : checkValV2 v octet = true) :
    ∃ x : UInt8, v = byteValue x := by
  have pure : checkVal v (.int .i8 false) = true := by
    cases v with
    | scalar sv => exact ok
    | boxPtr _ l => cases l <;> cases ok
    | optionVal o => cases o <;> cases ok
    | _ => cases ok
  let ⟨bits,h,fix⟩ := checkVal_int_iff.mp pure
  have lt : bits.toNat < Nat.pow 2 8 := by
    rw [← fix,toNat_truncateBits]
    exact Nat.mod_lt _ (Nat.succ_pos _)
  have same : BitVec.ofNat 128 (UInt8.ofNat bits.toNat).toNat = bits := by
    apply bitVec_eq_of_toNat_eq
    rw [u8_toNat_ofNat_of_lt lt,bv_toNat_ofNat_of_lt bits.isLt]
  refine ⟨UInt8.ofNat bits.toNat, ?_⟩
  unfold byteValue
  rw [same]
  exact h

private theorem bytes_checked {vs : List Val}
    (ok : checkValUniformV2 (fun v => checkValV2 v octet) vs = true) :
    ∃ xs : Bytes, vs = xs.map byteValue ∧ xs.length = vs.length := by
  induction vs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons v vs ih =>
    change (checkValV2 v octet &&
      checkValUniformV2 (fun v => checkValV2 v octet) vs) = true at ok
    let ⟨x,hx⟩ := byte_checked (bool_and_left ok)
    let ⟨xs,he,hl⟩ := ih (bool_and_right ok)
    refine ⟨x :: xs,?_,congrArg Nat.succ hl⟩
    rw [hx,he]
    rfl

theorem input_checked {vs : List Val} (ok : checkArgsMatchV2 vs [octets] = true) :
    ∃ xs : Bytes, vs = [array xs] ∧ xs.length = 8 := by
  cases vs with
  | nil => cases ok
  | cons v tail =>
    change (checkValV2 v octets && checkArgsMatchV2 tail []) = true at ok
    have h := bool_and_left ok
    have t := bool_and_right ok
    cases tail with
    | cons => cases t
    | nil =>
      cases v with
      | array vs =>
        change (Nat.beq vs.length 8 &&
          checkValUniformV2 (fun v => checkValV2 v octet) vs) = true at h
        let ⟨xs,he,hl⟩ := bytes_checked (bool_and_right h)
        exact ⟨xs,congrArg (fun s => [Val.array s]) he,
          hl.trans (nat_eq_of_beq (bool_and_left h))⟩
      | boxPtr _ l => cases l <;> cases h
      | optionVal o => cases o <;> cases h
      | _ => cases h

theorem eight {xs : Bytes} (h : xs.length = 8) :
    ∃ a b c d e f g k, xs = [a,b,c,d,e,f,g,k] := by
  cases xs with
  | nil => cases h
  | cons a xs =>
    cases xs with
    | nil => cases h
    | cons b xs =>
      cases xs with
      | nil => cases h
      | cons c xs =>
        cases xs with
        | nil => cases h
        | cons d xs =>
          cases xs with
          | nil => cases h
          | cons e xs =>
            cases xs with
            | nil => cases h
            | cons f xs =>
              cases xs with
              | nil => cases h
              | cons g xs =>
                cases xs with
                | nil => cases h
                | cons k xs =>
                  cases xs with
                  | nil => exact ⟨a,b,c,d,e,f,g,k,rfl⟩
                  | cons => cases h

end Branch
