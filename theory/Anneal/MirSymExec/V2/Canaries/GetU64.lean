-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Anneal.MirSymExec.V2.Canaries.Common

/-!
# Reading a little-endian word from a byte slice

For every valid call, eight bytes beginning at `i * 8` suffice to rule
out all three arithmetic panics, the indexing panic and the unwrap panic.
-/

public section

namespace Anneal.MirSymExec.V2.Canaries.GetU64

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.LoopInvV2 Anneal.MirSymExec.V2

@[expose] def word : MirTy := .int .i64 false
@[expose] def indexTy : MirTy := .int .isize false
@[expose] def ovTy : MirTy := .tuple [indexTy, .bool]
@[expose] def sliceTy : MirTy := .ref .shared (.slice u8Ty)
@[expose] def arrTy : MirTy := .array u8Ty 8

/-! ## Loading initialized bytes -/

private theorem decodeByte (b : UInt8) (prov : Option AllocId) :
    decodeValV2 profileV2TargetEndian u8Ty [.init b prov] =
      .ok (some (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)) := by
  have h := truncateBits_ofNat_of_lt .i8 (n := b.toNat) b.toBitVec.isLt
  change (match evalConstLit (.int .i8 false)
      (.scalar (BitVec.ofNat 128 b.toNat)) with
    | .ok v => Except.ok (some v)
    | .error k => Except.error k) = _
  unfold evalConstLit
  dsimp only
  rw [h, bne_self_eq_false]
  rfl

private theorem decodeBytes (m : MemoryState) :
    ∀ bs : List AllocByte, isSliceAllInit bs = true →
    ∃ vs, decodeFixedChunks 1 (decodeValV2 profileV2TargetEndian u8Ty)
      bs.length bs = .ok (some vs) ∧ vs.length = bs.length ∧
      checkValUniformV2 (fun v => checkValV2 v u8Ty) vs = true ∧
      refsValidInMemArray m u8Ty vs = true
  | [], _ => ⟨[], rfl, rfl, rfl, rfl⟩
  | .uninit :: _, h => by cases h
  | .init b prov :: bs, h => by
    let ⟨vs, hDecode, hLen, hChk, hRefs⟩ := decodeBytes m bs h
    let v := Val.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩
    refine ⟨v :: vs, ?_, congrArg Nat.succ hLen, ?_, hRefs⟩
    · dsimp only [List.length_cons, decodeFixedChunks]
      have hTake : (.init b prov :: bs).take 1 = [.init b prov] := rfl
      have hDrop : (.init b prov :: bs).drop 1 = bs := rfl
      rw [hTake, hDrop, decodeByte, hDecode]
    · change (checkValV2 v u8Ty &&
        checkValUniformV2 (fun x => checkValV2 x u8Ty) vs) = true
      rw [show checkValV2 v u8Ty = true from checkValV2_byte_scalar b, hChk]
      rfl

/-- A valid eight-byte slice supplies every premise of the array read,
including alignment, initialization and the payload checks for `unwrap`. -/
private theorem loadArray (m : MemoryState) (p : PtrVal)
    (hRef : refValidInMem m .shared (.slice u8Ty) (.slicePtr p 8) = .ok ()) :
    ∃ aid vs, p.allocId = some aid ∧
      loadIndirectV2 m arrTy ⟨aid, p.offsetBytes.toNat⟩ =
        .ok (some (.array vs)) ∧
      checkValV2 (.array vs) arrTy = true ∧
      refsValidInMem m arrTy (.array vs) = true := by
  let ⟨_, _, hNone, hSome⟩ :=
    sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem hRef)
  cases hAid : p.allocId with
  | none => exact False.elim ((by decide : (8 : UInt64).toNat ≠ 0) (hNone hAid).2)
  | some aid =>
    let ⟨a, hFind, hLive, hLe, _, hInit⟩ := hSome aid hAid
    let bs := (a.bytes.drop p.offsetBytes.toNat).take 8
    have hLen : bs.length = 8 :=
      list_drop_take_len p.offsetBytes.toNat 8 a.bytes hLe
    let ⟨vs, hDecode, hVs, hChk, hRefs⟩ := decodeBytes m bs hInit
    have hRead : readBytes m ⟨aid, p.offsetBytes.toNat⟩ 8 0 = .ok bs :=
      readBytes_ok_of_alloc hFind hLive (Nat.ble_eq_true_of_le hLe)
        (isAligned_zero a _)
    refine ⟨aid, vs, rfl, ?_, ?_, hRefs⟩
    · unfold loadIndirectV2
      rw [show layoutOfTyV2 arrTy = some ⟨8, 0⟩ from rfl]
      dsimp only
      rw [hRead]
      change decodeValV2 profileV2TargetEndian (.array u8Ty 8) bs = _
      unfold decodeValV2
      rw [show layoutOfTyV2 u8Ty = some ⟨1, 0⟩ from rfl]
      dsimp only
      rw [hLen] at hDecode
      rw [hLen, hDecode]
      rfl
    · change (Nat.beq vs.length 8 &&
        checkValUniformV2 (fun v => checkValV2 v u8Ty) vs) = true
      rw [hVs, hLen, hChk]
      rfl

/-! ## Subslice bounds and reference validity -/

private theorem subSlice (cm : CallerMemory) (p : PtrVal) (len : UInt64)
    (off : Nat) (hCM : validCallerMemory cm = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared (.slice u8Ty)
      (.slicePtr p len) = .ok ()) (hBound : off + 8 ≤ len.toNat) :
    ∃ p', p'.width = p.width ∧
      execSliceSubsliceOutcome (entryMemoryWithCaller cm) .shared .shared
        u8Ty p len off (off + 8) =
          .ok (.slicePtr p' 8) (entryMemoryWithCaller cm) ∧
      refValidInMem (entryMemoryWithCaller cm) .shared (.slice u8Ty)
        (.slicePtr p' 8) = .ok () := by
  have hSlice := sliceCheck_of_refValidInMem hRef
  let ⟨_, _, hNone, hSome⟩ := sliceFromRawPartsCheck_u8_inv hSlice
  have hStart := Nat.le_add_right off 8
  have hOff := Nat.le_trans hStart hBound
  have hLt : p.offsetBytes.toNat + off < Nat.pow 2 64 := by
    cases hAid : p.allocId with
    | none =>
      rw [(hNone hAid).2] at hBound
      exact False.elim (Nat.not_succ_le_zero _ hBound)
    | some aid =>
      let ⟨a, hFind, _, hLen, _⟩ := hSome aid hAid
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left hOff _) hLen)
        (entryMemoryWithCaller_bytes_lt cm hCM hFind)
  have hSub := sliceFromRawPartsCheck_u8_to_subslice off 8
    (outMut := Mutability.beq .shared .mut) (fun h => h) hSlice hBound hLt
  refine ⟨⟨p.allocId, UInt64.ofNat (p.offsetBytes.toNat + off), p.width⟩,
    rfl, ?_, refValidInMem_of_sliceCheck hSub⟩
  have hAdd := ptrAddInMem_u8_of_sliceCheck off hSlice hOff
  unfold execSliceSubsliceOutcome
  rw [ite_bool_false (b := !(isSizedNoRefV2Ty u8Ty ||
      isSharedRecord u8Ty && Mutability.beq .shared .shared &&
        Mutability.beq .shared .shared)) rfl,
    ite_bool_false (b := Mutability.beq .shared .shared &&
      Mutability.beq .shared .mut) rfl, hRef]
  dsimp only
  rw [ite_bool_false (b := !Nat.ble off (off + 8) || !Nat.ble (off + 8) len.toNat) (by
    rw [Nat.ble_eq_true_of_le hStart, Nat.ble_eq_true_of_le hBound]
    rfl), show layoutOfTyV2 u8Ty = some ⟨1, 0⟩ from rfl]
  dsimp only
  rw [hAdd]
  dsimp only
  rw [nat_add_sub_cancel_left]
  rfl

/-! ## Arithmetic on the slice endpoints -/

@[expose] def usizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

private theorem usizeNat {n : Nat} (h : n < intWidthModulus .isize) :
    (BitVec.ofNat 128 n).toNat = n :=
  toNat_bvOfNat_128 (Nat.lt_of_lt_of_le h (intWidthModulus_le_2_128 .isize))

private theorem usizeCheck {n : Nat} (h : n < intWidthModulus .isize) :
    checkValV2 (usizeVal n) indexTy = true := by
  have hWf : ScalarVal.wf ⟨.isize, false, BitVec.ofNat 128 n⟩ = true := by
    dsimp only [ScalarVal.wf]
    rw [truncateBits_ofNat_of_lt .isize h, beq_self_eq_true]
  dsimp only [usizeVal, indexTy, checkValV2, checkVal, Val.ty?]
  rw [hWf, ite_bool_true rfl]
  rfl

/-- Computing the endpoint also supplies the two obligations generated by
moving the fields of an overflow tuple. -/
@[expose] def checked (args : List Val) (m : MemoryState)
    (sv : SymValV2) (n : Nat) : Prop :=
  symObligationHoldsV2From args m (.checkVal sv ovTy) ∧
  (SymValV2.projField 1 sv).evalFrom args m = some (.bool false) ∧
  (SymValV2.projField 0 sv).evalFrom args m = some (usizeVal n) ∧
  checkValV2 (usizeVal n) indexTy = true

private theorem checked_of_eval {args : List Val} {m : MemoryState}
    {sv : SymValV2} {n : Nat} (h : n < intWidthModulus .isize)
    (hEv : sv.evalFrom args m = some (.tuple [usizeVal n, .bool false])) :
    checked args m sv n := by
  have hc := usizeCheck h
  refine ⟨⟨_, hEv, ?_⟩, ?_, ?_, hc⟩
  · change (checkValV2 (usizeVal n) indexTy && true) = true
    rw [hc]
    rfl
  · rw [SymValV2.evalFrom_projField, hEv]; rfl
  · rw [SymValV2.evalFrom_projField, hEv]; rfl

private theorem checkedMul8 {args : List Val} {m : MemoryState}
    {sv : SymValV2} {n : Nat}
    (hEv : sv.evalFrom args m = some (usizeVal n))
    (hn : n < intWidthModulus .isize)
    (h : n * 8 < intWidthModulus .isize) :
    checked args m (.binOp .mulWithOverflow sv (.conc (usizeVal 8))) (n * 8) := by
  apply checked_of_eval h
  rw [SymValV2.evalFrom_binOp, hEv, SymValV2.evalFrom_conc]
  have hBit := usizeNat hn
  have h8 : (BitVec.ofNat 128 8).toNat = 8 := rfl
  dsimp only [valBinOp?, usizeVal]
  rw [evalBinOp_mulWithOverflow_unsigned_eq .isize
    (b₁ := BitVec.ofNat 128 n) (b₂ := BitVec.ofNat 128 8)
    (by rw [hBit]; exact hn) (by decide), hBit, h8, nat_mod_eq_of_lt h,
    decide_eq_false (Nat.not_le_of_gt h)]

private theorem checkedInc {args : List Val} {m : MemoryState}
    {sv : SymValV2} {n : Nat}
    (hEv : sv.evalFrom args m = some (usizeVal n))
    (hn : n < intWidthModulus .isize)
    (h : n + 1 < intWidthModulus .isize) :
    checked args m (.binOp .addWithOverflow sv (.conc (usizeVal 1))) (n + 1) := by
  apply checked_of_eval h
  rw [SymValV2.evalFrom_binOp, hEv, SymValV2.evalFrom_conc]
  have hBit := usizeNat hn
  have h1 : (BitVec.ofNat 128 1).toNat = 1 := rfl
  dsimp only [valBinOp?, usizeVal]
  rw [evalBinOp_addWithOverflow_unsigned_eq .isize
    (b₁ := BitVec.ofNat 128 n) (b₂ := BitVec.ofNat 128 1)
    (by rw [hBit]; exact hn) (by decide), hBit, h1, nat_mod_eq_of_lt h,
    decide_eq_false (Nat.not_le_of_gt h)]

@[expose] def left : SymValV2 :=
  .binOp .mulWithOverflow (.arg 1) (.conc (usizeVal 8))

@[expose] def increment : SymValV2 :=
  .binOp .addWithOverflow (.arg 1) (.conc (usizeVal 1))

@[expose] def right : SymValV2 :=
  .binOp .mulWithOverflow (.projField 0 increment) (.conc (usizeVal 8))

@[expose] def bounds : SymValV2 :=
  .usizeRange (.projField 0 left) (.projField 0 right)

private theorem evalBounds {args : List Val} {m : MemoryState} (i : Nat)
    (hi : (SymValV2.arg 1).evalFrom args m = some (usizeVal i))
    (h : i * 8 + 8 < intWidthModulus .isize) :
    checked args m left (i * 8) ∧ checked args m increment (i + 1) ∧
    checked args m right (i * 8 + 8) ∧
    bounds.evalFrom args m =
      some (.range (UInt64.ofNat (i * 8)) (UInt64.ofNat (i * 8 + 8))) := by
  have hEq : (i + 1) * 8 = i * 8 + 8 := by rw [Nat.add_mul, Nat.one_mul]
  have hNext : i + 1 < intWidthModulus .isize := by
    have hMul := Nat.mul_le_mul_left (i + 1) (by decide : 1 ≤ 8)
    rw [Nat.mul_one, hEq] at hMul
    exact Nat.lt_of_le_of_lt hMul h
  have hI := Nat.lt_trans (Nat.lt_succ_self i) hNext
  have hStart := Nat.lt_of_le_of_lt (Nat.le_add_right (i * 8) 8) h
  have hl : checked args m left (i * 8) := checkedMul8 hi hI hStart
  have hn : checked args m increment (i + 1) := checkedInc hi hI hNext
  have hr : checked args m right (i * 8 + 8) := by
    rw [← hEq]
    exact checkedMul8 hn.2.2.1 hNext (by rw [hEq]; exact h)
  refine ⟨hl, hn, hr, ?_⟩
  rw [bounds, SymValV2.evalFrom_usizeRange, hl.2.2.1, hr.2.2.1]
  dsimp only [valUsizeRange?, rangeEndpoint?, usizeVal]
  rw [usizeNat hStart, usizeNat h]

/-! ## Checking the three fallible calls -/

@[expose] def errTy : MirTy := .struct_ ⟨393267476, 0, 0, [0]⟩ [.unit]

@[expose] def resultTy : MirTy :=
  .adtEnum
    { id := 3336364201, size := 9, alignLog2 := 0
    , discrWidth := .isize, discrSigned := true, discriminants := [0, 1]
    , tagOffset := 0, tagWidth := .i8, tagSigned := false
    , tagValidStart := 0, tagValidEnd := 1, encoding := .direct }
    [.struct_ ⟨869600214, 9, 0, [1]⟩ [arrTy],
      .struct_ ⟨1948947768, 9, 0, [1]⟩ [errTy]]

@[expose] def indexOp : CoreCallOp := .sliceIndexRange .shared u8Ty
@[expose] def arrayOp : CoreCallOp := .arrayTryFromSlice u8Ty 8
@[expose] def unwrapOp : CoreCallOp := .resultUnwrap arrTy errTy

@[expose] def sub : SymValV2 :=
  .coreCall .entry indexOp [.arg 0, bounds] [sliceTy, .range indexTy] sliceTy

@[expose] def result : SymValV2 :=
  .coreCall .entry arrayOp [sub] [sliceTy] resultTy

@[expose] def bytes : SymValV2 :=
  .coreCall .entry unwrapOp [result] [resultTy] arrTy

@[expose] def output : SymValV2 := .intFromBytes .little .i64 false bytes

private theorem evalIndex (args : List Val) (cm : CallerMemory)
    (p : PtrVal) (len : UInt64) (off : Nat) (hCM : validCallerMemory cm = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared (.slice u8Ty)
      (.slicePtr p len) = .ok ())
    (hc : checkValV2 (.slicePtr p len) sliceTy = true)
    (hBound : off + 8 ≤ len.toNat)
    (hPtr : (SymValV2.arg 0).evalFrom args (entryMemoryWithCaller cm) =
      some (.slicePtr p len))
    (hRange : bounds.evalFrom args (entryMemoryWithCaller cm) =
      some (.range (UInt64.ofNat off) (UInt64.ofNat (off + 8)))) :
    let m := entryMemoryWithCaller cm
    symObligationHoldsV2From args m (.coreCallReturns .entry indexOp
      [.arg 0, bounds] [sliceTy, .range indexTy] sliceTy) ∧
    ∃ p', sub.evalFrom args m = some (.slicePtr p' 8) ∧
      checkValV2 (.slicePtr p' 8) sliceTy = true ∧
      refValidInMem m .shared (.slice u8Ty) (.slicePtr p' 8) = .ok () := by
  let m := entryMemoryWithCaller cm
  let ⟨p', hw, hExec, hRef'⟩ := subSlice cm p len off hCM hRef hBound
  let r := Val.range (UInt64.ofNat off) (UInt64.ofNat (off + 8))
  have hCall : execCoreCallOpWithMemOutcome m indexOp
      [(sliceTy, .slicePtr p len), (.range indexTy, r)] sliceTy =
      .ok (.slicePtr p' 8) m := by
    change execSliceSubsliceOutcome m .shared .shared u8Ty p len
      (UInt64.ofNat off).toNat (UInt64.ofNat (off + 8)).toNat = _
    have hLt : off + 8 < Nat.pow 2 64 := Nat.lt_of_le_of_lt hBound len.toBitVec.isLt
    rw [toNat_uint64_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_add_right off 8) hLt),
      toNat_uint64_ofNat_lt hLt]
    exact hExec
  have hArgs : evalSymValsV2From args m [.arg 0, bounds] =
      some [.slicePtr p len, r] := by
    dsimp only [evalSymValsV2From, List.foldr, m]
    rw [hPtr, hRange]
  let ⟨hObs, hEv⟩ := SymValV2.coreCall_returns (mem := .entry)
    (op := indexOp) (tys := [sliceTy, .range indexTy]) rfl hArgs hCall
  refine ⟨hObs, p', hEv, ?_, hRef'⟩
  change IntWidth.beq p'.width .isize = true
  rw [hw]
  exact hc

private theorem evalArray (args : List Val) (m : MemoryState) (p : PtrVal)
    (hSub : sub.evalFrom args m = some (.slicePtr p 8))
    (hRef : refValidInMem m .shared (.slice u8Ty) (.slicePtr p 8) = .ok ()) :
    symObligationHoldsV2From args m
      (.coreCallReturns .entry arrayOp [sub] [sliceTy] resultTy) ∧
    symObligationHoldsV2From args m (.checkVal result resultTy) ∧
    symObligationHoldsV2From args m
      (.coreCallReturns .entry unwrapOp [result] [resultTy] arrTy) ∧
    symObligationHoldsV2From args m (.checkVal bytes arrTy) ∧
    ∃ out, output.evalFrom args m = some out ∧ checkValV2 out word = true := by
  let ⟨aid, vs, hAid, hLoad, hChk, hRefs⟩ := loadArray m p hRef
  let ok := Val.adtVal 0 (.tuple [.array vs])
  have hCall : execCoreCallOpWithMemOutcome m arrayOp
      [(sliceTy, .slicePtr p 8)] resultTy = .ok ok m := by
    have hPre : sliceChunkPrecheckV2 m u8Ty 8 p 8 = .ok 1 := by
      unfold sliceChunkPrecheckV2
      simp only [hRef]
      rfl
    change execSliceToArrayCall m arrayOp [(sliceTy, .slicePtr p 8)] resultTy = _
    unfold execSliceToArrayCall arrayOp sliceTy resultTy arrTy
    unfold arrTy at hLoad hChk
    simp only [hPre, hAid, hLoad, hChk]
    rfl
  have hArgs : evalSymValsV2From args m [sub] = some [.slicePtr p 8] := by
    dsimp only [evalSymValsV2From, List.foldr]
    rw [hSub]
  have hResult : result.evalFrom args m = some ok ∧
      symObligationHoldsV2From args m
        (.coreCallReturns .entry arrayOp [sub] [sliceTy] resultTy) := by
    let ⟨ho, he⟩ := SymValV2.coreCall_returns (mem := .entry)
      (op := arrayOp) (tys := [sliceTy]) rfl hArgs hCall
    exact ⟨he, ho⟩
  have hOk : checkValV2 ok resultTy = true := by
    change (checkValV2 (.array vs) arrTy && true) = true
    rw [hChk]
    rfl
  have hUnwrap : execCoreCallOpWithMemOutcome m unwrapOp
      [(resultTy, ok)] arrTy = .ok (.array vs) m := by
    change (if !checkValV2 (.array vs) arrTy || !refsValidInMem m arrTy (.array vs)
      then CoreCallOutcome.fault (valuesFaultV2 [] m [arrTy] [.array vs])
      else .ok (.array vs) m) = _
    rw [hChk, hRefs]
    rfl
  have hArg : evalSymValsV2From args m [result] = some [ok] := by
    dsimp only [evalSymValsV2From, List.foldr]
    rw [hResult.1]
  let ⟨hObs, hEv⟩ := SymValV2.coreCall_returns (mem := .entry)
    (op := unwrapOp) (tys := [resultTy]) rfl hArg hUnwrap
  let ⟨out, hOut, hChkOut⟩ :=
    checkValV2_valIntFromLeBytes (w := .i64) (s := false) hChk
  refine ⟨hResult.2, ⟨_, hResult.1, hOk⟩, hObs, ⟨_, hEv, hChk⟩,
    out, ?_, hChkOut⟩
  rw [output, SymValV2.evalFrom_intFromBytes,
    show bytes.evalFrom args m = some (.array vs) from hEv]
  exact hOut

/-! ## Captured MIR and symbolic execution

The Runtime(PostCleanup) body captured with `--overflow-checks` for

```rust
pub fn get_u64(data: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(data[i * size_of::<u64>()..(i + 1) * size_of::<u64>()]
        .try_into().unwrap())
}
```

Keep both calls to `size_of`, the partial moves and the overflow guards. -/

@[expose] def body : Body :=
  mkCanaryBody "rust-path-v1::get_u64"
    [word, sliceTy, indexTy, arrTy, resultTy, sliceTy, sliceTy, sliceTy,
      .range indexTy, indexTy, indexTy, indexTy, ovTy, indexTy, indexTy,
      indexTy, ovTy, indexTy, ovTy] 2
    [ { statements :=
          [ .storageLive 3, .storageLive 4, .storageLive 5
          , .storageLive 6, .storageLive 7
          , .assign ⟨7, []⟩ (.ref .shared ⟨1, [.deref]⟩)
          , .storageLive 8, .storageLive 9, .storageLive 10
          , .assign ⟨10, []⟩ (.use (.copy ⟨2, []⟩))
          , .storageLive 11 ]
        terminator := .coreCall (.memSizeOf word) [] ⟨11, []⟩ (some 1) .continue_ }
    , { statements :=
          [ .assign ⟨12, []⟩ (.binaryOp .mulWithOverflow
              (.copy ⟨10, []⟩) (.copy ⟨11, []⟩)) ]
        terminator := .assert (.move ⟨12, [.field 1 .bool]⟩) false
          (.overflow .mul) 2 .continue_ }
    , { statements :=
          [ .assign ⟨9, []⟩ (.use (.move ⟨12, [.field 0 indexTy]⟩))
          , .storageDead 11, .storageDead 10
          , .storageLive 13, .storageLive 14, .storageLive 15
          , .assign ⟨15, []⟩ (.use (.copy ⟨2, []⟩))
          , .assign ⟨16, []⟩ (.binaryOp .addWithOverflow (.copy ⟨15, []⟩)
              (.constant ⟨indexTy, .scalar (BitVec.ofNat 128 1)⟩)) ]
        terminator := .assert (.move ⟨16, [.field 1 .bool]⟩) false
          (.overflow .add) 3 .continue_ }
    , { statements :=
          [ .assign ⟨14, []⟩ (.use (.move ⟨16, [.field 0 indexTy]⟩))
          , .storageDead 15, .storageLive 17 ]
        terminator := .coreCall (.memSizeOf word) [] ⟨17, []⟩ (some 4) .continue_ }
    , { statements :=
          [ .assign ⟨18, []⟩ (.binaryOp .mulWithOverflow
              (.copy ⟨14, []⟩) (.copy ⟨17, []⟩)) ]
        terminator := .assert (.move ⟨18, [.field 1 .bool]⟩) false
          (.overflow .mul) 5 .continue_ }
    , { statements :=
          [ .assign ⟨13, []⟩ (.use (.move ⟨18, [.field 0 indexTy]⟩))
          , .storageDead 17, .storageDead 14
          , .assign ⟨8, []⟩ (.aggregateRange indexTy (.move ⟨9, []⟩) (.move ⟨13, []⟩))
          , .storageDead 13, .storageDead 9 ]
        terminator := .coreCall indexOp [.move ⟨7, []⟩, .move ⟨8, []⟩]
          ⟨6, []⟩ (some 6) .continue_ }
    , { statements :=
          [ .assign ⟨5, []⟩ (.ref .shared ⟨6, [.deref]⟩)
          , .storageDead 8, .storageDead 7 ]
        terminator := .coreCall arrayOp [.move ⟨5, []⟩] ⟨4, []⟩ (some 7) .continue_ }
    , { statements := [.storageDead 5]
        terminator := .coreCall unwrapOp [.move ⟨4, []⟩] ⟨3, []⟩ (some 8) .continue_ }
    , { statements := [.storageDead 4]
        terminator := .coreCall (.intFromLeBytes .i64 false) [.move ⟨3, []⟩]
          ⟨0, []⟩ (some 9) .continue_ }
    , { statements := [.storageDead 6, .storageDead 3]
        terminator := .return_ } ]

@[expose] def prog : Program :=
  { bodies := [body], pointerWidthBits := 64, mirProfileVersion := 2
  , scope := .crate, entryDefId := 0, overflowChecks := true
  , panicStrategy := .unwind, hasLocalPanicHandler := false }

private theorem tree :
    symExecTreeV2 body SymCutConfigV2.empty 64 (initSymFrameV2 0 body) [] =
      .ok (.assertGuard (.projField 1 left) false
        [ .reborrowValid .entry .shared (.slice u8Ty) (.arg 0)
        , .checkVal (.arg 0) sliceTy, .checkVal (.arg 1) indexTy
        , .checkVal (.conc (usizeVal 8)) indexTy
        , .checkVal left ovTy, .checkVal left ovTy ]
        (.assertGuard (.projField 1 increment) false
          [ .checkVal (.projField 0 left) indexTy, .checkVal (.arg 1) indexTy
          , .checkVal increment ovTy, .checkVal increment ovTy ]
          (.assertGuard (.projField 1 right) false
            [ .checkVal (.projField 0 increment) indexTy
            , .checkVal (.conc (usizeVal 8)) indexTy
            , .checkVal right ovTy, .checkVal right ovTy ]
            (.ret word output
              [ .checkVal (.projField 0 right) indexTy
              , .checkVal bounds (.range indexTy)
              , .coreCallReturns .entry indexOp [.arg 0, bounds]
                  [sliceTy, .range indexTy] sliceTy
              , .checkVal sub sliceTy
              , .reborrowValid .entry .shared (.slice u8Ty) sub
              , .checkVal sub sliceTy
              , .coreCallReturns .entry arrayOp [sub] [sliceTy] resultTy
              , .checkVal result resultTy
              , .coreCallReturns .entry unwrapOp [result] [resultTy] arrTy
              , .checkVal bytes arrTy, .checkVal output word ] .entry)
            (.abort (.overflow .mul) .continue_ .entry))
          (.abort (.overflow .add) .continue_ .entry))
        (.abort (.overflow .mul) .continue_ .entry)) := rfl

/-- The slice must contain the entire indexed word. This is a bound in the
natural numbers, so it cannot itself wrap. Every admitted call returns a
`u64` with the original caller memory, including at exact end-of-slice. -/
theorem get_u64_verified (q : Query) (hValid : ValidEntryArgsV2 body q)
    (p : PtrVal) (len : UInt64) (i : BitVec 128)
    (hArgs : q.args = [.slicePtr p len, .scalar ⟨.isize, false, i⟩])
    (hBound : i.toNat * 8 + 8 ≤ len.toNat) :
    ∃ out, checkValV2 out word = true ∧
      WellFormedV2 (entryProgForBody prog 0) q ∧
      BehaviorV2 (entryProgForBody prog 0) q (.returned ⟨out, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody prog 0) q
        (fun o => o = .returned ⟨out, q.callerMem⟩) := by
  let m := entryMemoryWithCaller q.callerMem
  have hMatch : checkArgsMatchV2 [.slicePtr p len, .scalar ⟨.isize, false, i⟩]
      [sliceTy, indexTy] = true := by
    have h := hValid.2.1
    rw [hArgs] at h
    exact h
  have hSlice : checkValV2 (.slicePtr p len) sliceTy = true :=
    ((Bool.and_eq_true _ _).mp hMatch).1
  have hCheckI : checkValV2 (.scalar ⟨.isize, false, i⟩) indexTy = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hMatch).2).1
  have hRef : refValidInMem m .shared (.slice u8Ty) (.slicePtr p len) = .ok () := by
    have h := hValid.2.2.1
    rw [hArgs] at h
    have hr : refsValidInMem m sliceTy (.slicePtr p len) = true :=
      ((Bool.and_eq_true _ _).mp h).1
    dsimp only [refsValidInMem, sliceTy] at hr
    cases hs : refValidInMem m .shared (.slice u8Ty) (.slicePtr p len) with
    | ok u => cases u; rfl
    | error k => rw [hs] at hr; cases hr
  have hArgLen : ∀ k, k < body.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? q.args k = some v := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨.slicePtr p len, rfl⟩
    | succ k1 =>
      cases k1 with
      | zero => rw [hArgs]; exact ⟨.scalar ⟨.isize, false, i⟩, rfl⟩
      | succ k2 =>
        exact False.elim (Nat.not_lt_zero k2
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  have hp : (SymValV2.arg 0).evalFrom q.args m = some (.slicePtr p len) := by
    rw [SymValV2.evalFrom_arg, hArgs]
    rfl
  have hi : (SymValV2.arg 1).evalFrom q.args m =
      some (.scalar ⟨.isize, false, i⟩) := by
    rw [SymValV2.evalFrom_arg, hArgs]
    rfl
  have hi' : (SymValV2.arg 1).evalFrom q.args m = some (usizeVal i.toNat) := by
    have he : BitVec.ofNat 128 i.toNat = i :=
      bitVec_eq_of_toNat_eq (Nat.mod_eq_of_lt i.isLt)
    rw [usizeVal, he]
    exact hi
  have hLt : i.toNat * 8 + 8 < intWidthModulus .isize :=
    Nat.lt_of_le_of_lt hBound len.toBitVec.isLt
  let ⟨hl, hn, hr, hRange⟩ := evalBounds i.toNat hi' hLt
  let ⟨ho, p', hs, hc, href⟩ := evalIndex q.args q.callerMem p len
    (i.toNat * 8) hValid.1 hRef hSlice hBound hp hRange
  let ⟨ha, hres, hu, hb, out, hev, hchk⟩ := evalArray q.args m p' hs href
  have hOutRef : refsValidInMem m word out = true := by cases out <;> rfl
  have hDisj : spansPairwiseDisjoint (valueAccessSpans m word out) = true :=
    by cases out <;> rfl
  refine ⟨out, hchk, symExecV2_exact_of_tree
    (p := prog) (defId := 0) (body := body) (q := q)
    (out := .returned ⟨out, q.callerMem⟩)
    (onCutBlock := fun _ _ _ => False)
    (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hValid rfl hArgLen tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) ?_⟩
  refine ⟨⟨⟨m, _, rfl, hp, hRef⟩, ⟨_, hp, hSlice⟩, ⟨_, hi, hCheckI⟩,
           ⟨usizeVal 8, rfl, rfl⟩, hl.1, hl.1, trivial⟩, Or.inl ⟨hl.2.1, ?_⟩⟩
  refine ⟨⟨⟨_, hl.2.2.1, hl.2.2.2⟩, ⟨_, hi, hCheckI⟩, hn.1, hn.1, trivial⟩,
          Or.inl ⟨hn.2.1, ?_⟩⟩
  refine ⟨⟨⟨_, hn.2.2.1, hn.2.2.2⟩, ⟨usizeVal 8, rfl, rfl⟩,
           hr.1, hr.1, trivial⟩, Or.inl ⟨hr.2.1,
         ⟨⟨⟨_, hr.2.2.1, hr.2.2.2⟩, ⟨_, hRange, rfl⟩, ho,
            ⟨_, hs, hc⟩, ⟨m, _, rfl, hs, href⟩, ⟨_, hs, hc⟩,
            ha, hres, hu, hb, ⟨_, hev, hchk⟩, trivial⟩,
          m, out, rfl, hev, hOutRef, hDisj, ?_⟩⟩⟩
  change TerminalOut.returned ⟨out, extractCallerMemory q.callerMem m⟩ =
    .returned ⟨out, q.callerMem⟩
  rw [show extractCallerMemory q.callerMem m = q.callerMem from
    extractCallerMemory_entry q.callerMem hValid.1]

end Anneal.MirSymExec.V2.Canaries.GetU64

end
