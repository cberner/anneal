-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedHeap
import TbSteps
import Anneal.InitLemmas
import Anneal.MirWp.Reflection

namespace EditSigned
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open Anneal.InitLemmas Anneal.MirWp

-- Both leaf update methods widen a u32 endpoint before adding a signed
-- delta. A negative delta moves the endpoint toward the start of the page.
abbrev u32 (n : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩

noncomputable def signed (i : Int) : Val :=
  .scalar ⟨.isize, true, truncateBits .isize (bvOfInt 128 i)⟩

abbrev success (v : Val) := Val.adtVal 0 (.tuple [v])

abbrev resultTy (ty error : MirTy) (l : AdtEnumLayout)
    (ok err : StructLayout) :=
  MirTy.adtEnum l [.struct_ ok [ty], .struct_ err [error]]

variable {x y : Nat} {d : Int} {l : AdtEnumLayout} {ok err : StructLayout}
  {ty error : MirTy} {v : Val}

private theorem u32_fits (h : x < 4294967296) :
    (BitVec.ofNat 128 x).toNat < intWidthModulus .i32 :=
  Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

theorem u32_ok (h : x < 4294967296) :
    checkValV2 (u32 x) (.int .i32 false) = true :=
  checkVal_scalar_of_toNat_lt (u32_fits h)

theorem signed_ok (i : Int) :
    checkValV2 (signed i) (.int .isize true) = true :=
  checkVal_scalar_truncateBits .isize true _

theorem result_ok (h : checkValV2 v ty = true) :
    checkValV2 (success v) (resultTy ty error l ok err) = true :=
  (bool_and_iff _ _).mpr ⟨h, rfl⟩

theorem pair_ok (i : Int) :
    checkValV2 (.tuple [signed i, .bool false])
      (.tuple [.int .isize true, .bool]) = true :=
  (bool_and_iff _ _).mpr ⟨signed_ok i, rfl⟩

private theorem u32_lt_half (h : x < 4294967296) :
    x < intWidthHalfModulus .isize :=
  Nat.lt_trans h (by decide)

private theorem u32_range (h : x < 4294967296) :
    -(2 ^ 63) ≤ Int.ofNat x ∧ Int.ofNat x < 2 ^ 63 :=
  ⟨int_negSucc_le_ofNat _ _, (int_ofNat_lt_iff _ _).mpr (u32_lt_half h)⟩

-- The unsigned residue of isize::MIN is exactly half the modulus.
-- Signed decoding must include that boundary in the negative branch.
theorem decode (h : -(2 ^ 63) ≤ d ∧ d < 2 ^ 63) :
    decodeScalar ⟨.isize, true, truncateBits .isize (bvOfInt 128 d)⟩ = d := by
  cases d with
  | ofNat n =>
    have half : n < intWidthHalfModulus .isize :=
      (int_ofNat_lt_iff _ _).mp h.2
    have bits := truncateBits_bvOfInt_ofNat_toNat .isize n
    rw [nat_mod_eq_of_lt (Nat.lt_trans half
      (intWidthHalfModulus_lt_modulus .isize))] at bits
    rw [decodeScalar_signed_of_lt_half (by rw [bits]; exact half), bits]
  | negSucc n =>
    have half : n + 1 ≤ intWidthHalfModulus .isize :=
      Nat.succ_le_succ ((int_negSucc_le_negSucc_iff _ _).mp h.1)
    have fits : n < intWidthModulus .isize :=
      Nat.lt_trans half (intWidthHalfModulus_lt_modulus .isize)
    have bits := truncateBits_bvOfInt_negSucc_toNat .isize n
    rw [nat_mod_eq_of_lt fits] at bits
    have high : intWidthHalfModulus .isize ≤
        intWidthModulus .isize - (n + 1) :=
      Nat.le_sub_of_add_le (Nat.add_le_add_left half _)
    have low := Nat.sub_lt (intWidth_modulus_pos .isize) (Nat.zero_lt_succ n)
    rw [decodeScalar_signed_of_ge_half (by rw [bits]; exact high)
      (by rw [bits]; exact low), bits, nat_sub_sub_self fits]
    rfl

private theorem wordRange {n : Nat} (h : n < 2 ^ 63) :
    -(2 ^ 63) ≤ Int.ofNat n ∧ Int.ofNat n < 2 ^ 63 :=
  ⟨int_negSucc_le_ofNat _ _, (int_ofNat_lt_iff _ _).mpr h⟩

theorem addWord (hx : x < 2 ^ 63) (hd : -(2 ^ 63) ≤ d ∧ d < 2 ^ 63)
    (hy : y < 2 ^ 63) (sum : Int.ofNat x + d = Int.ofNat y) :
    evalBinOp .addWithOverflow (signed (Int.ofNat x)) (signed d) =
      .ok (.tuple [signed (Int.ofNat y), .bool false]) := by
  dsimp only [evalBinOp, signed]
  rw [decode (wordRange hx), decode hd]
  change evalArithOp .addWithOverflow .isize true (Int.ofNat x) d = _
  dsimp only [evalArithOp]
  rw [ite_bool_false (b := false && _) rfl,
    ite_bool_false (b := true && false && _) rfl, sum, truncateScalar_signed_eq]
  simp only [BinOp.isUnchecked, BinOp.isOverflowing, Bool.and_false,
    ite_bool_false rfl, ite_true, signed_overflow_flag_eq]
  apply congrArg
    (fun b => Except.ok (Val.tuple [signed (Int.ofNat y), .bool b]))
  apply decide_eq_false
  intro h
  exact Or.elim h (int_not_lt_of_ge (wordRange hy).1)
    (int_not_le_of_gt (wordRange hy).2)

theorem add (hx : x < 4294967296) (hd : -(2 ^ 63) ≤ d ∧ d < 2 ^ 63)
    (hy : y < 4294967296) (sum : Int.ofNat x + d = Int.ofNat y) :
    evalBinOp .addWithOverflow (signed (Int.ofNat x)) (signed d) =
      .ok (.tuple [signed (Int.ofNat y), .bool false]) :=
  addWord (u32_lt_half hx) hd (u32_lt_half hy) sum

variable {tm : TbTypeMeta} {recv : MiriTypeFacts} {vs : List VTableDesc}
  {c : StructLayout} {e : EnumTy}

-- The integer conversion checks the error enum even on success. Keep
-- those checks explicit so the caller can supply its captured layouts.
theorem tryFrom (s : StateTb) (dst : Nat)
    {a b : IntWidth} {sa sb : Bool} {bits : BitVec 128}
    (admitted : enumAdmitted e = true)
    (kinds : Trusted.MirAst.natListBeq e.discriminants
      [0, 1, 2, 3, 4, 5] = true)
    (pair : intTryFromPairAdmitted a sa b sb = true)
    (well : (ScalarVal.mk a sa bits).wf = true)
    (lower : (if sb then signedMinInt b else 0) ≤ decodeScalar ⟨a, sa, bits⟩)
    (upper : decodeScalar ⟨a, sa, bits⟩ ≤
      (if sb then signedMaxInt b else unsignedMaxInt b))
    (cast : evalIntToIntCast (.scalar ⟨a, sa, bits⟩) (.int b sb) = .ok v) :
    execCoreCallTb tm dst recv s (.intTryFrom a sa b sb)
      [(.int a sa, .scalar ⟨a, sa, bits⟩)] [.none]
      (resultTy (.int b sb) (.struct_ c [.enum e]) l ok err) vs =
      (.ok (success v) s.mem, .none, s) := by
  have same (w : IntWidth) : IntWidth.beq w w = true := by cases w <;> rfl
  dsimp only [execCoreCallTb, execCoreCallOpWithVTablesOutcome,
    execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome, execCoreCallOp,
    execIntTryFrom, resultTy]
  rw [pair, same a, same b, well, admitted, kinds,
    bne_self_eq_false, bne_self_eq_false,
    decide_eq_false (int_not_lt_of_ge lower),
    decide_eq_false (int_not_lt_of_ge upper), cast]
  rfl

private theorem bits_u32 (h : x < 4294967296) :
    (BitVec.ofNat 128 x).toNat = x :=
  bv_toNat_ofNat_of_lt (Nat.lt_trans h (by decide))

theorem signed_of_u32 (h : x < 4294967296) :
    signed (Int.ofNat x) = .scalar ⟨.isize, true, BitVec.ofNat 128 x⟩ := by
  unfold signed
  apply congrArg (fun b => Val.scalar ⟨.isize, true, b⟩)
  apply bitVec_eq_of_toNat_eq
  rw [truncateBits_bvOfInt_ofNat_toNat, bits_u32 h,
    nat_mod_eq_of_lt (Nat.lt_trans (u32_lt_half h)
      (intWidthHalfModulus_lt_modulus .isize))]

theorem tryIsize (s : StateTb) (dst : Nat) (hx : x < 4294967296)
    (admitted : enumAdmitted e = true)
    (kinds : Trusted.MirAst.natListBeq e.discriminants
      [0, 1, 2, 3, 4, 5] = true) :
    execCoreCallTb tm dst recv s (.intTryFrom .i32 false .isize true)
      [(.int .i32 false, u32 x)] [.none]
      (resultTy (.int .isize true) (.struct_ c [.enum e]) l ok err) vs =
      (.ok (success (signed (Int.ofNat x))) s.mem, .none, s) := by
  have source := decodeScalar_unsigned_of_lt (u32_fits hx)
  rw [bits_u32 hx] at source
  refine tryFrom s dst admitted kinds rfl ?_ ?_ ?_ ?_
  · dsimp only [ScalarVal.wf]
    rw [truncateBits_of_toNat_lt (u32_fits hx), beq_self_eq_true]
  · rw [source]
    exact (u32_range hx).1
  · rw [source]
    exact (int_ofNat_le_iff _ _).mpr (Nat.le_sub_one_of_lt (u32_lt_half hx))
  · rw [evalIntToIntCast_unsigned, bits_u32 hx,
      nat_mod_eq_of_lt (show x < intWidthModulus .i32 from hx),
      nat_mod_eq_of_lt (Nat.lt_trans (u32_lt_half hx)
        (intWidthHalfModulus_lt_modulus .isize)), signed_of_u32 hx]

theorem tryU32 (s : StateTb) (dst : Nat) (hy : y < 4294967296)
    (admitted : enumAdmitted e = true)
    (kinds : Trusted.MirAst.natListBeq e.discriminants
      [0, 1, 2, 3, 4, 5] = true) :
    execCoreCallTb tm dst recv s (.intTryFrom .isize true .i32 false)
      [(.int .isize true, signed (Int.ofNat y))] [.none]
      (resultTy (.int .i32 false) (.struct_ c [.enum e]) l ok err) vs =
      (.ok (success (u32 y)) s.mem, .none, s) := by
  refine tryFrom s dst admitted kinds rfl
    (scalarWf_truncateBits .isize true _) ?_ ?_ ?_
  · rw [decode (u32_range hy)]
    exact int_ofNat_zero_le y
  · rw [decode (u32_range hy)]
    exact (int_ofNat_le_iff _ _).mpr (Nat.le_sub_one_of_lt hy)
  · have fits : (BitVec.ofNat 128 y).toNat < intWidthHalfModulus .isize :=
      Nat.lt_of_le_of_lt (Nat.mod_le _ _) (u32_lt_half hy)
    change evalIntToIntCast (signed (Int.ofNat y)) _ = _
    rw [signed_of_u32 hy,
      evalIntToIntCast_signed_of_nonneg .isize .i32 false fits,
      truncateBits_of_toNat_lt (u32_fits hy)]

theorem resultUnwrap (s : StateTb) (dst : Nat) {w : IntWidth} {sg : Bool}
    (valid : checkValV2 v (.int w sg) = true)
    (supported : isSupportedV2DataTy error = true) :
    execCoreCallTb tm dst recv s (.resultUnwrap (.int w sg) error)
      [(resultTy (.int w sg) error l ok err, success v)] [.none]
      (.int w sg) vs = (.ok v s.mem, .none, s) := by
  dsimp only [execCoreCallTb, execCoreCallOpWithVTablesOutcome,
    execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
    execCoreContractOpOutcome, resultTy, success]
  have refs : refsValidInMem s.mem (.int w sg) v = true := by
    cases v <;> rfl
  simp only [adtResultShapeV2, mirTy_beq_refl, supported, valid, refs]
  rfl

-- Operand evaluation threads the borrow state. The arithmetic itself
-- preserves that state and gives the resulting pair no tag.
theorem addRvalue {s s₁ s₂ : StateTb} {dst : Nat} {tys : List MirTy}
    {ls ls₁ ls₂ : TbTrace.Slots} {ts ts₁ ts₂ : TbTrace.Tags}
    {a b : Operand} {left right : Val}
    (lhs : evalPrimitiveOperandTb tys ls ts s a = .ok (left, ls₁, ts₁, s₁))
    (rhs : evalPrimitiveOperandTb tys ls₁ ts₁ s₁ b = .ok (right, ls₂, ts₂, s₂))
    (result : evalBinOp .addWithOverflow left right = .ok v) :
    evalRvalueTb tm (some dst) tys ls ts s ty (.binaryOp .addWithOverflow a b)
      vs = .ok (v, .none, ls₂, ts₂, s₂) := by
  dsimp only [evalRvalueTb]
  simp only [lhs, rhs, result]

end EditSigned
