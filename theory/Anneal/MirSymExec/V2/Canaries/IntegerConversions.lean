-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Anneal.MirSymExec.V2
public import Anneal.MirSymExec.V2.Canaries.Common
public import Anneal.Core.CoreContractCanaries

public section

namespace Anneal.MirSymExec.V2.Canaries.IntegerConversions

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.LoopInvV2 Anneal.MirSymExec.V2

@[expose] def u64Ty : MirTy := .int .i64 false
@[expose] def u128Ty : MirTy := .int .i128 false
@[expose] def shift64 : Operand :=
  .constant ⟨.int .i32 true, .scalar (BitVec.ofNat 128 64)⟩

/-- The default (overflow checks off) MIR of the xxh3 helper. Its two
widenings must preserve enough information to compute both product halves. -/
@[expose] def mul128AndXor : Body :=
  mkCanaryBody "rust-path-v1::mul128_and_xor"
    [u64Ty, u64Ty, u64Ty, u128Ty, u128Ty, u64Ty, u128Ty, u64Ty,
     u64Ty, u128Ty, u64Ty, u128Ty, u128Ty] 2
    [ { statements :=
          [ .storageLive 3, .storageLive 4, .storageLive 5
          , .assign ⟨5, []⟩ (.use (.copy ⟨1, []⟩)) ]
        terminator := .coreCall (.intFrom .i64 false .i128 false)
          [.move ⟨5, []⟩] ⟨4, []⟩ (some 1) .continue_ }
    , { statements :=
          [ .storageDead 5, .storageLive 6, .storageLive 7
          , .assign ⟨7, []⟩ (.use (.copy ⟨2, []⟩)) ]
        terminator := .coreCall (.intFrom .i64 false .i128 false)
          [.move ⟨7, []⟩] ⟨6, []⟩ (some 2) .continue_ }
    , { statements :=
          [ .storageDead 7
          , .assign ⟨3, []⟩ (.binaryOp .mul (.move ⟨4, []⟩) (.move ⟨6, []⟩))
          , .storageDead 6, .storageDead 4, .storageLive 8, .storageLive 9
          , .assign ⟨9, []⟩ (.use (.copy ⟨3, []⟩))
          , .assign ⟨8, []⟩ (.cast .intToInt (.move ⟨9, []⟩) u64Ty)
          , .storageDead 9, .storageLive 10, .storageLive 11, .storageLive 12
          , .assign ⟨12, []⟩ (.use (.copy ⟨3, []⟩))
          , .assign ⟨11, []⟩ (.binaryOp .shr (.move ⟨12, []⟩) shift64)
          , .storageDead 12
          , .assign ⟨10, []⟩ (.cast .intToInt (.move ⟨11, []⟩) u64Ty)
          , .storageDead 11
          , .assign ⟨0, []⟩ (.binaryOp .bitXor (.move ⟨8, []⟩) (.move ⟨10, []⟩))
          , .storageDead 10, .storageDead 8, .storageDead 3 ]
        terminator := .return_ } ]

private def widen (i : Nat) : SymValV2 :=
  .coreCall .entry (.intFrom .i64 false .i128 false) [.arg i] [u64Ty] u128Ty

private def wideOk (i : Nat) : SymObligationV2 :=
  .coreCallReturns .entry (.intFrom .i64 false .i128 false)
    [.arg i] [u64Ty] u128Ty

private def prodSv : SymValV2 := .binOp .mul (widen 0) (widen 1)
private def shrSv (x : SymValV2) : SymValV2 :=
  .binOp .shr x (.conc (.scalar ⟨.i32, true, BitVec.ofNat 128 64⟩))
private def lowSv : SymValV2 := .intCast u64Ty prodSv
private def highSv : SymValV2 := .intCast u64Ty (shrSv prodSv)
private def xorSv : SymValV2 := .binOp .bitXor lowSv highSv

private theorem mul_tree :
    symExecTreeV2 mul128AndXor SymCutConfigV2.empty 40
      (initSymFrameV2 0 mul128AndXor) [] =
    .ok (.ret u64Ty xorSv
      [.checkVal (.arg 0) u64Ty, wideOk 0, .checkVal (widen 0) u128Ty,
       .checkVal (.arg 1) u64Ty, wideOk 1, .checkVal (widen 1) u128Ty,
       .checkVal prodSv u128Ty, .checkVal prodSv u128Ty, .checkVal lowSv u64Ty,
       .checkVal prodSv u128Ty,
       .checkVal (shrSv prodSv) u128Ty, .checkVal highSv u64Ty,
       .checkVal xorSv u64Ty]) := rfl

private def val (w : IntWidth) (x : BitVec 128) : Val := .scalar ⟨w, false, x⟩

private theorem check128 (x : BitVec 128) :
    checkValV2 (val .i128 x) u128Ty = true :=
  checkValV2_int_iff.mpr ⟨x, rfl, truncateBits_of_toNat_lt x.isLt⟩

private theorem widen_eval {args : List Val} {m : MemoryState} {i : Nat}
    {x : BitVec 128} (hx : truncateBits .i64 x = x)
    (ha : Trusted.MirSemantics.getElem? args i = some (val .i64 x)) :
    symObligationHoldsV2From args m (wideOk i) ∧
    (widen i).evalFrom args m = some (val .i128 x) := by
  have hmod : Nat.mod x.toNat (intWidthModulus .i64) = x.toNat := by
    rw [← toNat_truncateBits, hx]
  apply SymValV2.coreCall_returns (ms := m) (vs := [val .i64 x]) rfl
  · dsimp only [evalSymValsV2From, List.foldr, SymValV2.evalFrom_arg]
    rw [ha]
  · apply coreCallOutcome_ok_of_primitive m (r := evalIntToIntCast
      (.scalar ⟨.i64, false, x⟩) u128Ty)
    change evalIntToIntCast (.scalar ⟨.i64, false, x⟩) u128Ty =
      .ok (val .i128 x)
    rw [u128Ty, evalIntToIntCast_unsigned, hmod, nat_mod_eq_of_lt (show x.toNat < intWidthModulus .i128 from x.isLt)]
    have h : BitVec.ofNat 128 x.toNat = x :=
      bitVec_eq_of_toNat_eq (Nat.mod_eq_of_lt x.isLt)
    rw [h]
    rfl

@[expose] def upper (x : BitVec 128) : BitVec 128 :=
  BitVec.ofNat 128 (Nat.shiftRight x.toNat 64)

private theorem upper_eval {args : List Val} {m : MemoryState}
    {x : SymValV2} {b : BitVec 128}
    (h : x.evalFrom args m = some (val .i128 b)) :
    (shrSv x).evalFrom args m = some (val .i128 (upper b)) := by
  rw [shrSv, SymValV2.evalFrom_binOp, h, SymValV2.evalFrom_conc]
  dsimp only [valBinOp?, val]
  rw [evalBinOp_shr_unsigned_signed_rhs_eq .i128 .i32 b.isLt (by decide)]
  rfl

private theorem narrow_eval {args : List Val} {m : MemoryState}
    {x : SymValV2} {b : BitVec 128}
    (h : x.evalFrom args m = some (val .i128 b)) :
    (SymValV2.intCast u64Ty x).evalFrom args m =
      some (val .i64 (truncateBits .i64 b)) := by
  rw [SymValV2.evalFrom_intCast, h]
  dsimp only [valIntCast?, val, u64Ty]
  rw [evalIntToIntCast_unsigned, nat_mod_eq_of_lt (show b.toNat < intWidthModulus .i128 from b.isLt)]
  have he : BitVec.ofNat 128 (Nat.mod b.toNat (intWidthModulus .i64)) =
      truncateBits .i64 b := by
    apply bitVec_eq_of_toNat_eq
    rw [toNat_truncateBits]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) b.isLt)
  rw [he]

private theorem check64 (b : BitVec 128) :
    checkValV2 (val .i64 (truncateBits .i64 b)) u64Ty = true :=
  checkValV2_int_iff.mpr ⟨_, rfl, truncateBits_idem _ _⟩

/-- XOR the low and high words of the full product. -/
@[expose] noncomputable def foldProduct (x y : BitVec 128) : Val :=
  let p := BitVec.ofNat 128 (x.toNat * y.toNat)
  .scalar ⟨.i64, false, truncateBits .i64 (BitVec.ofNat 128
    (Nat.xor (truncateBits .i64 p).toNat (truncateBits .i64 (upper p)).toNat))⟩

theorem mul128_and_xor_verified (q : Query) (hv : ValidEntryArgsV2 mul128AndXor q) :
    ∃ x y : BitVec 128, q.args = [.scalar ⟨.i64, false, x⟩,
      .scalar ⟨.i64, false, y⟩] ∧
      WellFormedV2 (mkCanaryProg mul128AndXor) q ∧
      BehaviorV2 (mkCanaryProg mul128AndXor) q
        (.returned ⟨foldProduct x y, q.callerMem⟩) ∧
      SatisfiesPostV2 (mkCanaryProg mul128AndXor) q
        (fun o => o = .returned ⟨foldProduct x y, q.callerMem⟩) := by
  let ⟨a, b, ha, hca, hcb⟩ := checkArgsMatchV2_pair_inv
    (t0 := u64Ty) (t1 := u64Ty) hv.2.1
  let ⟨x, hx, htx⟩ := checkValV2_int_iff.mp hca
  let ⟨y, hy, hty⟩ := checkValV2_int_iff.mp hcb
  subst hx
  subst hy
  refine ⟨x, y, ha, ?_⟩
  let m := entryMemoryWithCaller q.callerMem
  let ⟨hox, hex⟩ := widen_eval (m := m) (args := q.args) (i := 0) htx
    (by rw [ha]; rfl)
  let ⟨hoy, hey⟩ := widen_eval (m := m) (args := q.args) (i := 1) hty
    (by rw [ha]; rfl)
  let p := BitVec.ofNat 128 (x.toNat * y.toNat)
  have hprod : prodSv.evalFrom q.args m = some (val .i128 p) := by
    rw [prodSv, SymValV2.evalFrom_binOp, hex, hey]
    dsimp only [valBinOp?, val]
    rw [evalBinOp_mul_unsigned_eq .i128 x.isLt y.isLt]
    have hlt (z : BitVec 128) (ht : truncateBits .i64 z = z) :
        z.toNat < intWidthModulus .i64 := by
      have h := nat_mod_lt z.toNat (intWidth_modulus_pos .i64)
      rw [← toNat_truncateBits, ht] at h
      exact h
    have hfit : x.toNat * y.toNat < intWidthModulus .i128 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt (hlt y hty)))
        (Nat.mul_lt_mul_of_pos_right (hlt x htx) (intWidth_modulus_pos .i64))
    rw [nat_mod_eq_of_lt hfit]
  have hsh := upper_eval hprod
  have hlo := narrow_eval hprod
  have hhi := narrow_eval hsh
  have hout : xorSv.evalFrom q.args m = some (foldProduct x y) := by
    rw [xorSv, lowSv, highSv, SymValV2.evalFrom_binOp, hlo, hhi]
    dsimp only [valBinOp?, val]
    have hlt (z : BitVec 128) :
        (truncateBits .i64 z).toNat < intWidthModulus .i64 := by
      rw [toNat_truncateBits]
      exact nat_mod_lt _ (intWidth_modulus_pos _)
    rw [evalBinOp_bitXor_eq .i64 false _ _ (hlt p) (hlt (upper p))]
    rfl
  have hlen : ∀ k, k < mul128AndXor.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? q.args k = some v := by
    intro k hk
    rw [ha]
    cases k with
    | zero => exact ⟨_, rfl⟩
    | succ k =>
      cases k with
      | zero => exact ⟨_, rfl⟩
      | succ k =>
        exact False.elim (Nat.not_lt_zero k
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  exact symExecV2_exact_of_tree
    (p := mkCanaryProg mul128AndXor) (defId := 0) (body := mul128AndXor)
    (out := .returned ⟨foldProduct x y, q.callerMem⟩)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hv rfl hlen mul_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    ⟨⟨⟨_, by rw [SymValV2.evalFrom_arg, ha]; rfl, hca⟩, hox, ⟨_, hex, check128 x⟩,
      ⟨_, by rw [SymValV2.evalFrom_arg, ha]; rfl, hcb⟩, hoy, ⟨_, hey, check128 y⟩,
      ⟨_, hprod, check128 p⟩, ⟨_, hprod, check128 p⟩, ⟨_, hlo, check64 p⟩,
      ⟨_, hprod, check128 p⟩, ⟨_, hsh, check128 (upper p)⟩,
      ⟨_, hhi, check64 (upper p)⟩, ⟨_, hout, check64 _⟩, trivial⟩,
      m, _, rfl, hout, rfl, rfl, by rw [extractCallerMemory_entry q.callerMem hv.1]⟩

open Anneal.Core

-- Pinned sysroot layout IDs for Result<u64, TryFromIntError>.
@[expose] def kind : EnumTy := { canaryIntErrorKindEnum with id := 1318756111 }
@[expose] def errLayout : StructLayout := ⟨913966284, 1, 0, [0]⟩
@[expose] def errTy : MirTy := .struct_ errLayout [.enum kind]
@[expose] def okLayout : StructLayout := ⟨1194353995, 16, 3, [8]⟩
@[expose] def badLayout : StructLayout := ⟨181070041, 16, 3, [1]⟩
@[expose] def layout : AdtEnumLayout :=
  { id := 3795055295, size := 16, alignLog2 := 3
  , discrWidth := .isize, discrSigned := true, discriminants := [0, 1]
  , tagOffset := 0, tagWidth := .i8, tagSigned := false
  , tagValidStart := 0, tagValidEnd := 1, encoding := .direct }
@[expose] def variants : List MirTy :=
  [.struct_ okLayout [u64Ty], .struct_ badLayout [errTy]]
@[expose] def resultTy : MirTy := .adtEnum layout variants
@[expose] def narrowOp : CoreCallOp := .intTryFrom .i128 false .i64 false
@[expose] def unwrapOp : CoreCallOp := .resultUnwrap u64Ty errTy

/-- `fn high(y: u128) -> u64 { (y >> 64).try_into().unwrap() }`. -/
@[expose] def high : Body :=
  mkCanaryBody "rust-path-v1::high" [u64Ty, u128Ty, resultTy, u128Ty, u128Ty] 1
    [ { statements :=
          [ .storageLive 2, .storageLive 3, .storageLive 4
          , .assign ⟨4, []⟩ (.use (.copy ⟨1, []⟩))
          , .assign ⟨3, []⟩ (.binaryOp .shr (.move ⟨4, []⟩) shift64)
          , .storageDead 4 ]
        terminator := .coreCall narrowOp [.move ⟨3, []⟩] ⟨2, []⟩
          (some 1) .continue_ }
    , { statements := [.storageDead 3]
        terminator := .coreCall unwrapOp [.move ⟨2, []⟩] ⟨0, []⟩
          (some 2) .continue_ }
    , { statements := [.storageDead 2], terminator := .return_ } ]

private def shifted := shrSv (.arg 0)
private def checked : SymValV2 := .coreCall .entry narrowOp [shifted] [u128Ty] resultTy
private def unwrapped : SymValV2 := .coreCall .entry unwrapOp [checked] [resultTy] u64Ty

private theorem high_tree :
    symExecTreeV2 high SymCutConfigV2.empty 16 (initSymFrameV2 0 high) [] =
      .ok (.ret u64Ty unwrapped
        [ .checkVal (.arg 0) u128Ty, .checkVal shifted u128Ty
        , .coreCallReturns .entry narrowOp [shifted] [u128Ty] resultTy
        , .checkVal checked resultTy
        , .coreCallReturns .entry unwrapOp [checked] [resultTy] u64Ty
        , .checkVal unwrapped u64Ty ]) := rfl

private theorem high_ok (m : MemoryState) (y : BitVec 128) :
    let out := val .i64 (upper y)
    let ok := Val.adtVal 0 (.tuple [out])
    execCoreCallOpWithMemOutcome m narrowOp [(u128Ty, val .i128 (upper y))]
      resultTy = .ok ok m ∧
    execCoreCallOpWithMemOutcome m unwrapOp [(resultTy, ok)] u64Ty = .ok out m ∧
    checkValV2 ok resultTy = true ∧ checkValV2 out u64Ty = true := by
  have hlt : Nat.shiftRight y.toNat 64 < Nat.pow 2 64 := by
    have hs : Nat.shiftRight y.toNat 64 = Nat.div y.toNat (Nat.pow 2 64) :=
      Nat.shiftRight_eq_div_pow y.toNat 64
    rw [hs]
    exact nat_div_lt_of_lt_mul y.isLt
  have hbits : (upper y).toNat < intWidthModulus .i64 := by
    rw [upper, bv_toNat_ofNat_of_lt (Nat.lt_of_lt_of_le hlt (by decide))]
    exact hlt
  have hcheck : checkValV2 (val .i64 (upper y)) u64Ty = true :=
    checkValV2_int_iff.mpr ⟨_, rfl, truncateBits_of_toNat_lt hbits⟩
  refine ⟨?_, ?_, ?_, hcheck⟩
  · exact coreCallOutcome_ok_of_primitive m
      (intTryFrom_u128_u64_ok_of_lt m _ hlt
        layout okLayout badLayout errLayout kind rfl rfl)
  · exact resultUnwrap_ok_of_int m layout variants
      .i64 false errTy ⟨.i64, false, upper y⟩ rfl rfl hcheck
  · change (checkValV2 (val .i64 (upper y)) u64Ty && true) = true
    rw [hcheck]
    rfl

theorem high_verified (q : Query) (hv : ValidEntryArgsV2 high q) :
    ∃ y : BitVec 128, q.args = [.scalar ⟨.i128, false, y⟩] ∧
      WellFormedV2 (mkCanaryProg high) q ∧
      BehaviorV2 (mkCanaryProg high) q
        (.returned ⟨.scalar ⟨.i64, false, upper y⟩, q.callerMem⟩) ∧
      SatisfiesPostV2 (mkCanaryProg high) q
        (fun o => o = .returned ⟨.scalar ⟨.i64, false, upper y⟩, q.callerMem⟩) := by
  let ⟨a, ha, hca⟩ := checkArgsMatchV2_singleton_inv (t0 := u128Ty) hv.2.1
  let ⟨y, hy, _⟩ := checkValV2_int_iff.mp hca
  subst hy
  refine ⟨y, ha, ?_⟩
  let m := entryMemoryWithCaller q.callerMem
  let out := val .i64 (upper y)
  let ok := Val.adtVal 0 (.tuple [out])
  have hsh : shifted.evalFrom q.args m = some (val .i128 (upper y)) :=
    upper_eval (x := .arg 0) (by rw [SymValV2.evalFrom_arg, ha]; rfl)
  let ⟨hc, hu, hck, hval⟩ := high_ok m y
  have hs : evalSymValsV2From q.args m [shifted] = some [val .i128 (upper y)] := by
    dsimp only [evalSymValsV2From, List.foldr]
    rw [hsh]
  let ⟨hoc, hec⟩ := SymValV2.coreCall_returns (op := narrowOp) (mem := .entry)
    (ms := m) (tys := [u128Ty]) (dstTy := resultTy) (v := ok) rfl hs hc
  have hr : evalSymValsV2From q.args m [checked] = some [ok] := by
    dsimp only [evalSymValsV2From, List.foldr, checked]
    rw [hec]
  let ⟨hou, heu⟩ := SymValV2.coreCall_returns (op := unwrapOp) (mem := .entry)
    (ms := m) (tys := [resultTy]) (dstTy := u64Ty) (v := out) rfl hr hu
  have hlen : ∀ k, k < high.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? q.args k = some v := by
    intro k hk
    rw [ha]
    cases k with
    | zero => exact ⟨_, rfl⟩
    | succ k => exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hk))
  exact symExecV2_exact_of_tree
    (p := mkCanaryProg high) (defId := 0) (body := high)
    (out := .returned ⟨out, q.callerMem⟩)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hv rfl hlen high_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    ⟨⟨⟨_, by rw [SymValV2.evalFrom_arg, ha]; rfl, hca⟩,
      ⟨_, hsh, check128 _⟩, hoc, ⟨_, hec, hck⟩, hou, ⟨_, heu, hval⟩, trivial⟩,
      m, out, rfl, heu, rfl, rfl, by rw [extractCallerMemory_entry q.callerMem hv.1]⟩

/-- Removing the right shift exposes the first overflowing value. The
conversion returns `Err` and its unwrap cannot discharge the path. -/
theorem unshifted_overflow :
    let x := SymValV2.conc (.scalar ⟨.i128, false, BitVec.ofNat 128 (Nat.pow 2 64)⟩)
    let r := SymValV2.coreCall .entry narrowOp [x] [u128Ty] resultTy
    r.evalFrom [] MemoryState.empty = some (Val.adtVal 1 (.tuple [.tuple [.enumVal kind 2]])) ∧
    (SymValV2.coreCall .entry unwrapOp [r] [resultTy] u64Ty).evalFrom []
      MemoryState.empty = none ∧
    ¬symObligationHoldsV2From [] MemoryState.empty
      (.coreCallReturns .entry unwrapOp [r] [resultTy] u64Ty) := by
  refine ⟨rfl, ?_⟩
  exact SymValV2.coreCall_panicked (ms := MemoryState.empty)
    (vs := [Val.adtVal 1 (.tuple [.tuple [.enumVal kind 2]])]) rfl rfl rfl

/-- Failure of the unwrap is a panic, distinct from missing coverage in the
executor and from an arithmetic fault. -/
theorem unshifted_overflow_diagnostic :
    let x := SymValV2.conc (.scalar ⟨.i128, false, BitVec.ofNat 128 (Nat.pow 2 64)⟩)
    let r := SymValV2.coreCall .entry narrowOp [x] [u128Ty] resultTy
    (SymValV2.coreCall .entry unwrapOp [r] [resultTy] u64Ty).evalResultFrom []
      MemoryState.empty = .error (.panicked unwrapOp) := rfl

end Anneal.MirSymExec.V2.Canaries.IntegerConversions

end
