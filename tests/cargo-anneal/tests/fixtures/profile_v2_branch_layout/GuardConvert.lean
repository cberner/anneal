-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditSigned
import Spec

namespace GuardConvert
open Trusted.MirAst Trusted.MirSemantics
open Anneal.InitLemmas Anneal.MirWp EditSigned

variable {l : AdtEnumLayout} {ok err : StructLayout} {tm : TbTypeMeta}
  {recv : MiriTypeFacts} {vs : List VTableDesc} {c : StructLayout} {e : EnumTy}

private theorem word_bits {x : Nat} (h : x < intWidthModulus .isize) :
    (BitVec.ofNat 128 x).toNat = x :=
  bv_toNat_ofNat_of_lt
    (Nat.lt_of_lt_of_le h (intWidthModulus_le_pow_128 .isize))

private theorem signed_of_word {x : Nat} (h : x < intWidthModulus .isize) :
    signed (Int.ofNat x) = .scalar ⟨.isize, true, BitVec.ofNat 128 x⟩ := by
  unfold signed
  apply congrArg (fun b => Val.scalar ⟨.isize, true, b⟩)
  apply bitVec_eq_of_toNat_eq
  rw [truncateBits_bvOfInt_ofNat_toNat, nat_mod_eq_of_lt h, word_bits h]

theorem toSigned (s : StateTb) (dst : Nat) {x : Nat} (hx : x < 2 ^ 63)
    (admitted : enumAdmitted e = true)
    (kinds : Trusted.MirAst.natListBeq e.discriminants
      [0, 1, 2, 3, 4, 5] = true) :
    execCoreCallTb tm dst recv s (.intTryFrom .isize false .isize true)
      [(.int .isize false, Spec.word x)] [.none]
      (resultTy (.int .isize true) (.struct_ c [.enum e]) l ok err) vs =
      (.ok (success (signed (Int.ofNat x))) s.mem, .none, s) := by
  have bound := Nat.lt_trans hx (intWidthHalfModulus_lt_modulus .isize)
  have fits : (BitVec.ofNat 128 x).toNat < intWidthModulus .isize :=
    Nat.lt_of_le_of_lt (Nat.mod_le _ _) bound
  have source := decodeScalar_unsigned_of_lt fits
  rw [word_bits bound] at source
  refine tryFrom s dst admitted kinds rfl ?_ ?_ ?_ ?_
  · dsimp only [ScalarVal.wf]
    rw [truncateBits_of_toNat_lt fits, beq_self_eq_true]
  · rw [source]
    exact int_negSucc_le_ofNat _ _
  · rw [source]
    exact (int_ofNat_le_iff _ _).mpr (Nat.le_sub_one_of_lt hx)
  · rw [evalIntToIntCast_unsigned, word_bits bound, nat_mod_eq_of_lt bound,
      nat_mod_eq_of_lt bound, signed_of_word bound]

theorem toWord (s : StateTb) (dst : Nat) {x : Nat} (hx : x < 2 ^ 63)
    (admitted : enumAdmitted e = true)
    (kinds : Trusted.MirAst.natListBeq e.discriminants
      [0, 1, 2, 3, 4, 5] = true) :
    execCoreCallTb tm dst recv s (.intTryFrom .isize true .isize false)
      [(.int .isize true, signed (Int.ofNat x))] [.none]
      (resultTy (.int .isize false) (.struct_ c [.enum e]) l ok err) vs =
      (.ok (success (Spec.word x)) s.mem, .none, s) := by
  have bound := Nat.lt_trans hx (intWidthHalfModulus_lt_modulus .isize)
  have source := EditSigned.decode (d := Int.ofNat x)
    ⟨int_negSucc_le_ofNat _ _, (int_ofNat_lt_iff _ _).mpr hx⟩
  refine tryFrom s dst admitted kinds rfl
    (scalarWf_truncateBits .isize true _) ?_ ?_ ?_
  · rw [source]
    exact int_ofNat_zero_le x
  · rw [source]
    exact (int_ofNat_le_iff _ _).mpr (Nat.le_sub_one_of_lt bound)
  · change evalIntToIntCast (signed (Int.ofNat x)) _ = _
    rw [signed_of_word bound]
    exact evalIntToIntCast_signed_same_width false rfl
      (Nat.lt_of_le_of_lt (Nat.mod_le _ _) bound)

end GuardConvert
