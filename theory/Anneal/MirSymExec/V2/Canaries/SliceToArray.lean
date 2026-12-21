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
public import Anneal.Stdlib.SliceExt
public import Anneal.Stdlib.Mem
public import Anneal.Stdlib.Array

/-!
# Slice-to-Array Canary (`Anneal.MirSymExec.V2.Canaries.SliceToArray`)

Canary 20 verifies, through the symbolic executor, the body that `rustc`
captures for xxh3's

```rust
fn get_u64(data: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(
        data[i * size_of::<u64>()..(i + 1) * size_of::<u64>()]
            .try_into()
            .unwrap(),
    )
}
```

with overflow checks off. Each `size_of::<u64>()` is a `memSizeOf` core call
that evaluates to `8`. The range evaluates to `.rangeVal`, the indexing and
the conversion to `.coreCallVal`, and the `unwrap` to `.resultOkPayload`.
When `(i + 1) * 8 ≤ data.len()`, every obligation holds,
so the function returns the eight bytes at `i * 8` as a little-endian `u64`
and reaches neither the indexing panic nor the `unwrap` panic
(`canary_get_u64_verified`).
-/

public section

namespace Anneal.MirSymExec.V2.Canaries

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.LoopInvV2 Anneal.MirSymExec.V2 Anneal.Stdlib Anneal.Stdlib.Array

/-! ## Canary 20: `get_u64` (`data[a..b].try_into().unwrap()`) -/

/-- `usize`. -/
@[expose] def gu64UsizeTy : MirTy := .int .isize false

/-- `&[u8]`. -/
@[expose] def gu64SliceTy : MirTy := .ref .shared (.slice u8Ty)

/-- `[u8; 8]`. -/
@[expose] def gu64ArrTy : MirTy := .array u8Ty 8

/-- `TryFromSliceError`, as captured. -/
@[expose] def gu64ErrTy : MirTy :=
  .struct_ (StructLayout.mk 393267476 0 0 [0]) [.unit]

/-- `Result<[u8; 8], TryFromSliceError>`, as captured. -/
@[expose] def gu64ResTy : MirTy :=
  .adtEnum
    { id := 3336364201, size := 9, alignLog2 := 0, discrWidth := .isize
    , discrSigned := true, discriminants := [0, 1], tagOffset := 0
    , tagWidth := .i8, tagSigned := false, tagValidStart := 0
    , tagValidEnd := 1, encoding := .direct }
    [ .struct_ (StructLayout.mk 869600214 9 0 [1]) [gu64ArrTy]
    , .struct_ (StructLayout.mk 1948947768 9 0 [1]) [gu64ErrTy] ]

/-- The captured body of `get_u64`, statement for statement. -/
@[expose] def getU64Body : Body :=
  mkCanaryBody "canary::get_u64"
    [ u64Ty, gu64SliceTy, gu64UsizeTy, gu64ArrTy, gu64ResTy, gu64SliceTy
    , gu64SliceTy, gu64SliceTy, .range gu64UsizeTy, gu64UsizeTy, gu64UsizeTy
    , gu64UsizeTy, gu64UsizeTy, gu64UsizeTy, gu64UsizeTy, gu64UsizeTy ] 2
    [ { statements :=
          [ .storageLive 3, .storageLive 4, .storageLive 5, .storageLive 6
          , .storageLive 7
          , .assign ⟨7, []⟩ (.ref .shared ⟨1, [.deref]⟩)
          , .storageLive 8, .storageLive 9, .storageLive 10
          , .assign ⟨10, []⟩ (.use (.copy ⟨2, []⟩))
          , .storageLive 11 ]
        terminator := .coreCall (.memSizeOf u64Ty) [] ⟨11, []⟩ (some 1)
          .continue_ }
    , { statements :=
          [ .assign ⟨9, []⟩ (.binaryOp .mul (.move ⟨10, []⟩) (.move ⟨11, []⟩))
          , .storageDead 11, .storageDead 10
          , .storageLive 12, .storageLive 13, .storageLive 14
          , .assign ⟨14, []⟩ (.use (.copy ⟨2, []⟩))
          , .assign ⟨13, []⟩ (.binaryOp .add (.move ⟨14, []⟩)
              (.constant ⟨gu64UsizeTy, .scalar (BitVec.ofNat 128 1)⟩))
          , .storageDead 14, .storageLive 15 ]
        terminator := .coreCall (.memSizeOf u64Ty) [] ⟨15, []⟩ (some 2)
          .continue_ }
    , { statements :=
          [ .assign ⟨12, []⟩ (.binaryOp .mul (.move ⟨13, []⟩) (.move ⟨15, []⟩))
          , .storageDead 15, .storageDead 13
          , .assign ⟨8, []⟩ (.aggregateRange gu64UsizeTy (.move ⟨9, []⟩)
              (.move ⟨12, []⟩))
          , .storageDead 12, .storageDead 9 ]
        terminator := .coreCall (.sliceIndexRange .shared u8Ty)
          [.move ⟨7, []⟩, .move ⟨8, []⟩] ⟨6, []⟩ (some 3) .continue_ }
    , { statements :=
          [ .assign ⟨5, []⟩ (.ref .shared ⟨6, [.deref]⟩)
          , .storageDead 8, .storageDead 7 ]
        terminator := .coreCall (.arrayTryFromSlice u8Ty 8) [.move ⟨5, []⟩]
          ⟨4, []⟩ (some 4) .continue_ }
    , { statements := [.storageDead 5]
        terminator := .coreCall (.resultUnwrap gu64ArrTy gu64ErrTy)
          [.move ⟨4, []⟩] ⟨3, []⟩ (some 5) .continue_ }
    , { statements := [.storageDead 4]
        terminator := .coreCall (.intFromLeBytes .i64 false) [.move ⟨3, []⟩]
          ⟨0, []⟩ (some 6) .continue_ }
    , { statements := [.storageDead 6, .storageDead 3]
        terminator := .return_ } ]

@[expose] def getU64Prog : Program := mkCanaryProg getU64Body

/-- The `usize` scalar with value `n`, for `n < 2^64`. -/
@[expose] def gu64Usz (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩
/-- `i * 8`, the range start (`size_of::<u64>()` is `8`). -/
@[expose] def gu64Lo : SymValV2 := .binOp .mul (.arg 1) (.conc (gu64Usz 8))
/-- `i + 1`. -/
@[expose] def gu64Succ : SymValV2 := .binOp .add (.arg 1) (.conc (gu64Usz 1))
/-- `(i + 1) * 8`, the range end. -/
@[expose] def gu64Hi : SymValV2 := .binOp .mul gu64Succ (.conc (gu64Usz 8))
/-- `i * 8..(i + 1) * 8`. -/
@[expose] def gu64Range : SymValV2 := .rangeVal gu64Lo gu64Hi
/-- `&data[i * 8..(i + 1) * 8]`. -/
@[expose] def gu64Sub : SymValV2 :=
  .coreCallVal .entry (.sliceIndexRange .shared u8Ty)
    [gu64SliceTy, .range gu64UsizeTy] [.arg 0, gu64Range] gu64SliceTy
/-- `<[u8; 8]>::try_from(&data[i * 8..(i + 1) * 8])`. -/
@[expose] def gu64Try : SymValV2 :=
  .coreCallVal .entry (.arrayTryFromSlice u8Ty 8) [gu64SliceTy] [gu64Sub]
    gu64ResTy
/-- The `unwrap` of `gu64Try`. -/
@[expose] def gu64Arr : SymValV2 := .resultOkPayload gu64Try
/-- `u64::from_le_bytes` of `gu64Arr`, the return value. -/
@[expose] def gu64Out : SymValV2 := .intFromBytes .little .i64 false gu64Arr

/-- The data pointer of `data[i * 8..]`. -/
@[expose] def gu64SubPtr (p : PtrVal) (i : Nat) : PtrVal :=
  ⟨p.allocId, UInt64.ofNat (p.offsetBytes.toNat + i * 8), p.width⟩

/-- `u64::from_le_bytes(raw)`. -/
@[expose] noncomputable def gu64LeVal (raw : List UInt8) : Val :=
  .scalar ⟨.i64, false,
    truncateBits .i64 (BitVec.ofNat 128 (decodeUInt .little raw))⟩

/-- The symbolic tree of `get_u64`: one `return` leaf with eighteen
obligations and no cut. -/
theorem canary_get_u64_tree :
    symExecTreeV2 getU64Body SymCutConfigV2.empty 60
      (initSymFrameV2 0 getU64Body) [] =
      .ok (.ret u64Ty gu64Out
        [ .reborrowValid .entry .shared (.slice u8Ty) (.arg 0)
        , .checkVal (.arg 0) gu64SliceTy
        , .checkVal (.arg 1) gu64UsizeTy
        , .checkVal (.conc (gu64Usz 8)) gu64UsizeTy
        , .checkVal gu64Lo gu64UsizeTy
        , .checkVal (.arg 1) gu64UsizeTy
        , .checkVal gu64Succ gu64UsizeTy
        , .checkVal (.conc (gu64Usz 8)) gu64UsizeTy
        , .checkVal gu64Hi gu64UsizeTy
        , .checkVal gu64Range (.range gu64UsizeTy)
        , .checkVal gu64Sub gu64SliceTy
        , .reborrowValid .entry .shared (.slice u8Ty) gu64Sub
        , .checkVal gu64Sub gu64SliceTy
        , .checkVal gu64Try gu64ResTy
        , .refsValid gu64Arr gu64ArrTy
        , .checkVal gu64Arr gu64ArrTy
        , .checkVal gu64Arr gu64ArrTy
        , .checkVal gu64Out u64Ty ] .entry) := rfl

/-! ### Lemmas for `canary_get_u64_verified` -/

private theorem gu64_b_lt (b : UInt8) : b.toNat < uintMod .i8 := by
  change b.toNat < 256; exact b.toBitVec.isLt

private theorem gu64_decode_u8 (b : UInt8) (pr : Option AllocId) :
    decodeValV2 profileV2TargetEndian (.int .i8 false) [.init b pr] =
      .ok (some (.scalar (mkUint .i8 b.toNat))) := by
  have hTr : truncateBits .i8 (BitVec.ofNat 128 b.toNat) =
      BitVec.ofNat 128 b.toNat := stdlib_truncateBits_ofNat_of_lt (gu64_b_lt b)
  have hBne : (truncateBits .i8 (BitVec.ofNat 128 b.toNat) !=
      BitVec.ofNat 128 b.toNat) = false := by
    rw [hTr]; unfold bne; rw [beq_self_eq_true]; rfl
  have hDecU : decodeUInt .little [b] = b.toNat := by
    change b.toNat + 256 * 0 = b.toNat
    rw [Nat.mul_zero, Nat.add_zero]
  change (match evalConstLit (.int .i8 false)
      (.scalar (BitVec.ofNat 128 (decodeUInt .little [b]))) with
    | Except.ok v => Except.ok (some v)
    | Except.error k => Except.error k) = _
  rw [hDecU]
  change (match (if (truncateBits .i8 (BitVec.ofNat 128 b.toNat) !=
        BitVec.ofNat 128 b.toNat) = true then Except.error FaultKind.unsupported
      else Except.ok (Val.scalar ⟨.i8, false,
        truncateBits .i8 (BitVec.ofNat 128 b.toNat)⟩)) with
    | Except.ok v => Except.ok (some v)
    | Except.error k => Except.error k) = _
  rw [hBne, ite_false_of (fun hc => by cases hc)]
  rfl

private theorem gu64_decodeChunks :
    ∀ (bs : List AllocByte) (raw : List UInt8), initBytes? bs = some raw →
      decodeFixedChunks 1 (decodeValV2 profileV2TargetEndian (.int .i8 false))
        bs.length bs = .ok (some (u8ValsOfList raw))
  | [], raw, h => by
    injection h with hR
    subst hR
    rfl
  | .uninit :: _, _, h => by cases h
  | .init b pr :: rest, raw, h => by
    cases hRest : initBytes? rest with
    | none =>
      change (match initBytes? rest with
        | some bs => some (b :: bs)
        | none => none) = some raw at h
      rw [hRest] at h
      cases h
    | some raw' =>
      change (match initBytes? rest with
        | some bs => some (b :: bs)
        | none => none) = some raw at h
      rw [hRest] at h
      injection h with hR
      subst hR
      change (match decodeValV2 profileV2TargetEndian (.int .i8 false)
          [.init b pr],
          decodeFixedChunks 1
            (decodeValV2 profileV2TargetEndian (.int .i8 false))
            rest.length rest with
        | Except.error k, _ => Except.error k
        | _, Except.error k => Except.error k
        | Except.ok none, _ => Except.ok none
        | _, Except.ok none => Except.ok none
        | Except.ok (some v), Except.ok (some vs) =>
          Except.ok (some (v :: vs))) = _
      rw [gu64_decode_u8 b pr, gu64_decodeChunks rest raw' hRest]
      rfl

private theorem gu64_isAligned_zero (a : Allocation) (byteOff : Nat) :
    isAligned a byteOff 0 = true := by
  unfold isAligned
  rw [Nat.ble_eq_true_of_le (Nat.zero_le a.alignLog2),
    show Nat.pow 2 0 = 1 from rfl]
  have hMod : Nat.mod byteOff 1 = 0 :=
    Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (nat_mod_lt byteOff (Nat.zero_lt_succ 0)))
  rw [hMod]
  rfl

private theorem gu64_le_drop_length {n : Nat} :
    ∀ (xs : List AllocByte) (off : Nat), off + n ≤ xs.length →
      n ≤ (xs.drop off).length
  | xs, 0, h => by rw [Nat.zero_add] at h; exact h
  | [], off + 1, h => by
    rw [Nat.add_right_comm] at h
    exact False.elim (Nat.not_succ_le_zero (off + n) h)
  | _ :: xs, off + 1, h => by
    rw [Nat.add_right_comm] at h
    exact gu64_le_drop_length xs off (Nat.le_of_succ_le_succ h)

private theorem gu64_take_drop_length {xs : List AllocByte} {off n : Nat}
    (h : off + n ≤ xs.length) : ((xs.drop off).take n).length = n :=
  Anneal.Stdlib.Mem.list_take_length_of_le _ n (gu64_le_drop_length xs off h)

/-- Eight initialized bytes in bounds of a live allocation load as a `[u8; 8]`
value. -/
private theorem gu64_load_arr8 {m : MemoryState} {aid : AllocId}
    {a : Allocation} {off : Nat}
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hBnd : off + 8 ≤ a.bytes.length)
    (hInit : isSliceAllInit ((a.bytes.drop off).take 8) = true) :
    ∃ raw : List UInt8, raw.length = 8 ∧
      loadIndirectV2 m (.array u8Ty 8) ⟨aid, off⟩ =
        .ok (some (.array (u8ValsOfList raw))) := by
  let ⟨raw, hRaw, hRawLen⟩ :=
    Anneal.Stdlib.Mem.initBytes?_some_of_isSliceAllInit hInit
  have hLen := gu64_take_drop_length hBnd
  refine ⟨raw, by rw [hRawLen, hLen], ?_⟩
  have hInB : isInBounds a off 8 = true := Nat.ble_eq_true_of_le hBnd
  have hRead : readBytes m ⟨aid, off⟩ 8 0 = .ok ((a.bytes.drop off).take 8) :=
    readBytes_ok_of_alloc hFind hLive hInB (gu64_isAligned_zero a off)
  have hChunks := gu64_decodeChunks ((a.bytes.drop off).take 8) raw hRaw
  rw [hLen] at hChunks
  change (match readBytes m ⟨aid, off⟩ 8 0 with
    | Except.error k => Except.error k
    | Except.ok bytes =>
      decodeValV2 profileV2TargetEndian (.array u8Ty 8) bytes) = _
  rw [hRead]
  dsimp only
  change (if !Nat.beq ((a.bytes.drop off).take 8).length (8 * 1) then
      Except.error FaultKind.unsupported
    else
      match decodeFixedChunks 1
          (decodeValV2 profileV2TargetEndian (.int .i8 false)) 8
          ((a.bytes.drop off).take 8) with
      | Except.error k => Except.error k
      | Except.ok none => Except.ok none
      | Except.ok (some vs) => Except.ok (some (Val.array vs))) = _
  rw [hLen, ite_bool_false (rfl : (!Nat.beq 8 (8 * 1)) = false), hChunks]

private theorem gu64_byteArrayVals :
    ∀ raw : List UInt8, byteArrayVals? (u8ValsOfList raw) = some raw
  | [] => rfl
  | b :: rest => by
    have hBits : (mkUint .i8 b.toNat).bits.toNat = b.toNat := by
      change (truncateBits .i8 (BitVec.ofNat 128 b.toNat)).toNat = b.toNat
      rw [stdlib_truncateBits_ofNat_of_lt (gu64_b_lt b)]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (gu64_b_lt b) (by decide))
    have hWf : (mkUint .i8 b.toNat).wf = true :=
      scalarWf_truncateBits .i8 false _
    change (if IntWidth.beq (mkUint .i8 b.toNat).width .i8 &&
        !(mkUint .i8 b.toNat).signed && (mkUint .i8 b.toNat).wf then
      match byteArrayVals? (u8ValsOfList rest) with
      | some bs => some (UInt8.ofNat (mkUint .i8 b.toNat).bits.toNat :: bs)
      | none => none
    else none) = _
    rw [hWf, ite_bool_true (rfl : (IntWidth.beq (mkUint .i8 b.toNat).width
        .i8 && !(mkUint .i8 b.toNat).signed && true) = true),
      gu64_byteArrayVals rest, hBits,
      u8_eq_of_toNat_eq (u8_toNat_ofNat_of_lt (u8_toNat_lt b))]


private theorem gu64_sub_call {cm : CallerMemory} {p : PtrVal} {len : UInt64}
    {lo hi : Nat}
    (hCM : validCallerMemory cm = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared (.slice u8Ty)
      (.slicePtr p len) = .ok ())
    (hLoHi : lo ≤ hi) (hHi : hi ≤ len.toNat) :
    execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
        (.sliceIndexRange .shared u8Ty)
        [(gu64SliceTy, .slicePtr p len),
         (.range gu64UsizeTy, .range (UInt64.ofNat lo) (UInt64.ofNat hi))]
        gu64SliceTy =
      .ok (.slicePtr ⟨p.allocId, UInt64.ofNat (p.offsetBytes.toNat + lo),
          p.width⟩ (UInt64.ofNat (hi - lo))) (entryMemoryWithCaller cm) := by
  have hHi64 : hi < Nat.pow 2 64 := Nat.lt_of_le_of_lt hHi (u64_toNat_lt len)
  have hLo64 : lo < Nat.pow 2 64 := Nat.lt_of_le_of_lt hLoHi hHi64
  have hAdd := (Anneal.Stdlib.SliceExt.u8_subslice_ptrAdd_and_refValid
    (outMut := .shared) hCM (fun h => by cases h) hRef hLoHi hHi).1
  change execCoreContractOpOutcome (entryMemoryWithCaller cm)
      (.sliceIndexRange .shared u8Ty)
      [(.ref .shared (.slice u8Ty), .slicePtr p len),
       (.range (.int .isize false), .range (UInt64.ofNat lo) (UInt64.ofNat hi))]
      (.ref .shared (.slice u8Ty)) = _
  rw [Anneal.Stdlib.SliceExt.execCoreContractOpOutcome_sliceIndexRange_slice,
    u64_toNat_ofNat_of_lt hLo64, u64_toNat_ofNat_of_lt hHi64]
  exact Anneal.Stdlib.SliceExt.execSliceSubsliceOutcome_ok rfl rfl hRef hLoHi
    hHi rfl hAdd

private theorem gu64_try_call (m : MemoryState) (p : PtrVal) (len : UInt64)
    (aid : AllocId) (arr : Val)
    (hRef : refValidInMem m .shared (.slice u8Ty) (.slicePtr p len) = .ok ())
    (hLen : len.toNat = 8)
    (hAid : p.allocId = some aid)
    (hLoad : loadIndirectV2 m (.array u8Ty 8) ⟨aid, p.offsetBytes.toNat⟩ =
      .ok (some arr))
    (hChk : checkValV2 arr (.array u8Ty 8) = true) :
    execCoreCallOpWithMemOutcome m (.arrayTryFromSlice u8Ty 8)
        [(gu64SliceTy, .slicePtr p len)] gu64ResTy =
      .ok (.adtVal 0 (.tuple [arr])) m := by
  have hPre : sliceChunkPrecheckV2 m u8Ty 8 p len = .ok 1 :=
    Anneal.Core.sliceChunkPrecheck_u8x8_of_valid m p len hRef
  have hBeq : Nat.beq len.toNat 8 = true := by rw [hLen]; rfl
  change execCoreContractOpOutcome m (.arrayTryFromSlice u8Ty 8)
      [(gu64SliceTy, .slicePtr p len)] gu64ResTy = _
  unfold execCoreContractOpOutcome gu64ResTy gu64SliceTy gu64ArrTy gu64ErrTy
  unfold execSliceToArrayCall
  simp only [hPre, hBeq, hAid, hLoad, hChk]
  rfl


private theorem gu64_toNat_ofNat {n : Nat} (h : n < Nat.pow 2 64) :
    (BitVec.ofNat 128 n).toNat = n :=
  Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

private theorem gu64_mul_eval {a b : Nat} (ha : a < Nat.pow 2 64)
    (hb : b < Nat.pow 2 64) (hab : a * b < Nat.pow 2 64) :
    valBinOp? .mul (gu64Usz a) (gu64Usz b) = some (gu64Usz (a * b)) := by
  have ha' : (BitVec.ofNat 128 a).toNat < intWidthModulus .isize := by
    rw [gu64_toNat_ofNat ha]; exact ha
  have hb' : (BitVec.ofNat 128 b).toNat < intWidthModulus .isize := by
    rw [gu64_toNat_ofNat hb]; exact hb
  dsimp only [valBinOp?, gu64Usz]
  rw [evalBinOp_mul_unsigned_eq .isize ha' hb']
  dsimp only
  rw [gu64_toNat_ofNat ha, gu64_toNat_ofNat hb]
  change some (Val.scalar ⟨.isize, false,
    BitVec.ofNat 128 (Nat.mod (a * b) (Nat.pow 2 64))⟩) = _
  rw [nat_mod_eq_of_lt hab]

private theorem gu64_add_eval {a b : Nat} (ha : a < Nat.pow 2 64)
    (hb : b < Nat.pow 2 64) (hab : a + b < Nat.pow 2 64) :
    valBinOp? .add (gu64Usz a) (gu64Usz b) = some (gu64Usz (a + b)) := by
  have ha' : (BitVec.ofNat 128 a).toNat < intWidthModulus .isize := by
    rw [gu64_toNat_ofNat ha]; exact ha
  have hb' : (BitVec.ofNat 128 b).toNat < intWidthModulus .isize := by
    rw [gu64_toNat_ofNat hb]; exact hb
  dsimp only [valBinOp?, gu64Usz]
  rw [evalBinOp_add_unsigned_eq .isize ha' hb']
  dsimp only
  rw [gu64_toNat_ofNat ha, gu64_toNat_ofNat hb]
  change some (Val.scalar ⟨.isize, false,
    BitVec.ofNat 128 (Nat.mod (a + b) (Nat.pow 2 64))⟩) = _
  rw [nat_mod_eq_of_lt hab]

private theorem gu64_checkUsz {n : Nat} (h : n < Nat.pow 2 64) :
    checkValV2 (gu64Usz n) gu64UsizeTy = true :=
  checkValV2_int_iff.mpr
    ⟨_, rfl, truncateBits_of_toNat_lt (by rw [gu64_toNat_ofNat h]; exact h)⟩

/-- The bounds that `(i + 1) * 8 ≤ len` gives. -/
private theorem gu64_bounds {i : Nat} {len : UInt64}
    (hLen : (i + 1) * 8 ≤ len.toNat) :
    i < Nat.pow 2 64 ∧ i + 1 < Nat.pow 2 64 ∧ i * 8 < Nat.pow 2 64 ∧
      (i + 1) * 8 < Nat.pow 2 64 ∧ i * 8 ≤ (i + 1) * 8 ∧
      (i + 1) * 8 - i * 8 = 8 := by
  have hHi : (i + 1) * 8 < Nat.pow 2 64 :=
    Nat.lt_of_le_of_lt hLen (u64_toNat_lt len)
  have hSucc : (i + 1) * 8 = i * 8 + 8 := Nat.succ_mul i 8
  have hLoLe : i * 8 ≤ (i + 1) * 8 := by
    rw [hSucc]; exact Nat.le_add_right _ _
  have hLo : i * 8 < Nat.pow 2 64 := Nat.lt_of_le_of_lt hLoLe hHi
  have hI1 : i + 1 < Nat.pow 2 64 := by
    have h := Nat.mul_le_mul_left (i + 1) (by decide : 1 ≤ 8)
    rw [Nat.mul_one] at h
    exact Nat.lt_of_le_of_lt h hHi
  have hI : i < Nat.pow 2 64 := Nat.lt_trans (Nat.lt_succ_self i) hI1
  refine ⟨hI, hI1, hLo, hHi, hLoLe, ?_⟩
  rw [hSucc, Nat.add_sub_cancel_left]

section
variable (p : PtrVal) (len : UInt64) (i : Nat) (cm : CallerMemory)

private theorem gu64Lo_eval (hLen : (i + 1) * 8 ≤ len.toNat) :
    gu64Lo.evalInMem [.slicePtr p len, gu64Usz i] cm =
      some (gu64Usz (i * 8)) := by
  let ⟨hI, _, hLo, _, _, _⟩ := gu64_bounds hLen
  change valBinOp? .mul (gu64Usz i) (gu64Usz 8) = _
  exact gu64_mul_eval hI (by decide) hLo

private theorem gu64Succ_eval (hLen : (i + 1) * 8 ≤ len.toNat) :
    gu64Succ.evalInMem [.slicePtr p len, gu64Usz i] cm =
      some (gu64Usz (i + 1)) := by
  let ⟨hI, hI1, _, _, _, _⟩ := gu64_bounds hLen
  change valBinOp? .add (gu64Usz i) (gu64Usz 1) = _
  exact gu64_add_eval hI (by decide) hI1

private theorem gu64Hi_eval (hLen : (i + 1) * 8 ≤ len.toNat) :
    gu64Hi.evalInMem [.slicePtr p len, gu64Usz i] cm =
      some (gu64Usz ((i + 1) * 8)) := by
  let ⟨_, hI1, _, hHi, _, _⟩ := gu64_bounds hLen
  change (match gu64Succ.evalInMem [.slicePtr p len, gu64Usz i] cm with
    | none => none
    | some lv => valBinOp? .mul lv (gu64Usz 8)) = _
  rw [gu64Succ_eval p len i cm hLen]
  exact gu64_mul_eval hI1 (by decide) hHi

private theorem gu64Range_eval (hLen : (i + 1) * 8 ≤ len.toNat) :
    gu64Range.evalInMem [.slicePtr p len, gu64Usz i] cm =
      some (.range (UInt64.ofNat (i * 8)) (UInt64.ofNat ((i + 1) * 8))) := by
  let ⟨_, _, hLo, hHi, _, _⟩ := gu64_bounds hLen
  change (SymValV2.rangeVal gu64Lo gu64Hi).evalInMem _ cm = _
  rw [SymValV2.evalInMem_rangeVal, gu64Lo_eval p len i cm hLen,
    gu64Hi_eval p len i cm hLen]
  change some (Val.range (UInt64.ofNat (BitVec.ofNat 128 (i * 8)).toNat)
    (UInt64.ofNat (BitVec.ofNat 128 ((i + 1) * 8)).toNat)) = _
  rw [gu64_toNat_ofNat hLo, gu64_toNat_ofNat hHi]


private theorem gu64_sub_ref (hCM : validCallerMemory cm = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared (.slice u8Ty)
      (.slicePtr p len) = .ok ())
    (hLen : (i + 1) * 8 ≤ len.toNat) :
    refValidInMem (entryMemoryWithCaller cm) .shared (.slice u8Ty)
      (.slicePtr (gu64SubPtr p i) (UInt64.ofNat 8)) = .ok () := by
  let ⟨_, _, _, _, hLoLe, hDiff⟩ := gu64_bounds hLen
  have h := (Anneal.Stdlib.SliceExt.u8_subslice_ptrAdd_and_refValid
    (outMut := .shared) hCM (fun h => by cases h) hRef hLoLe hLen).2
  rw [hDiff] at h
  exact h

/-- The eight bytes of `data[i * 8..(i + 1) * 8]` are initialized and load as
a `[u8; 8]`. -/
private theorem gu64_sub_load (hCM : validCallerMemory cm = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared (.slice u8Ty)
      (.slicePtr p len) = .ok ())
    (hLen : (i + 1) * 8 ≤ len.toNat) :
    ∃ (aid : AllocId) (raw : List UInt8),
      p.allocId = some aid ∧ raw.length = 8 ∧
      (gu64SubPtr p i).offsetBytes.toNat = p.offsetBytes.toNat + i * 8 ∧
      loadIndirectV2 (entryMemoryWithCaller cm) (.array u8Ty 8)
        ⟨aid, p.offsetBytes.toNat + i * 8⟩ =
        .ok (some (.array (u8ValsOfList raw))) := by
  let ⟨_, _, _, _, hLoLe, _⟩ := gu64_bounds hLen
  have hSub := gu64_sub_ref p len i cm hCM hRef hLen
  let ⟨_, _, hNoneInv, hSomeInv⟩ :=
    sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem hSub)
  let ⟨_, _, _, hSomeInv0⟩ :=
    sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem hRef)
  have h8 : (UInt64.ofNat 8).toNat = 8 := rfl
  cases hAid : p.allocId with
  | none =>
    let ⟨_, hLen0⟩ := hNoneInv hAid
    rw [h8] at hLen0
    cases hLen0
  | some aid =>
    let ⟨a0, hFind0, _, hBnd0, _, _⟩ := hSomeInv0 aid hAid
    have hBytes := entryMemoryWithCaller_bytes_lt cm hCM hFind0
    have hOffLt : p.offsetBytes.toNat + i * 8 < Nat.pow 2 64 :=
      Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hLoLe hLen) _) hBnd0)
        hBytes
    have hOff : (gu64SubPtr p i).offsetBytes.toNat =
        p.offsetBytes.toNat + i * 8 := u64_toNat_ofNat_of_lt hOffLt
    let ⟨a, hFind, hLive, hBnd, _, hInit⟩ := hSomeInv aid hAid
    rw [h8, hOff] at hBnd hInit
    let ⟨raw, hRawLen, hLoad⟩ := gu64_load_arr8 hFind hLive hBnd hInit
    exact ⟨aid, raw, rfl, hRawLen, hOff, hLoad⟩

private theorem gu64Sub_eval (hCM : validCallerMemory cm = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared (.slice u8Ty)
      (.slicePtr p len) = .ok ())
    (hLen : (i + 1) * 8 ≤ len.toNat) :
    gu64Sub.evalInMem [.slicePtr p len, gu64Usz i] cm =
      some (.slicePtr (gu64SubPtr p i) (UInt64.ofNat 8)) := by
  let ⟨_, _, _, _, hLoLe, hDiff⟩ := gu64_bounds hLen
  have hA0 : (SymValV2.arg 0).evalFrom [.slicePtr p len, gu64Usz i]
      (entryMemoryWithCaller cm) = some (.slicePtr p len) := rfl
  have hR : gu64Range.evalFrom [.slicePtr p len, gu64Usz i]
      (entryMemoryWithCaller cm) =
      some (.range (UInt64.ofNat (i * 8)) (UInt64.ofNat ((i + 1) * 8))) :=
    gu64Range_eval p len i cm hLen
  have hVs : evalSymValsV2From [.slicePtr p len, gu64Usz i]
      (entryMemoryWithCaller cm) [.arg 0, gu64Range] =
      some [.slicePtr p len,
        .range (UInt64.ofNat (i * 8)) (UInt64.ofNat ((i + 1) * 8))] := by
    dsimp only [evalSymValsV2From, List.foldr]
    rw [hA0, hR]
  change (SymValV2.coreCallVal .entry (.sliceIndexRange .shared u8Ty)
    [gu64SliceTy, .range gu64UsizeTy] [.arg 0, gu64Range] gu64SliceTy).evalFrom
    _ (entryMemoryWithCaller cm) = _
  rw [SymValV2.evalFrom_coreCallVal]
  change (match evalSymValsV2From [.slicePtr p len, gu64Usz i]
      (entryMemoryWithCaller cm) [.arg 0, gu64Range] with
    | none => none
    | some vs => valCoreCallMem? (entryMemoryWithCaller cm)
        (.sliceIndexRange .shared u8Ty) [gu64SliceTy, .range gu64UsizeTy] vs
        gu64SliceTy) = _
  rw [hVs]
  change (match execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.sliceIndexRange .shared u8Ty)
      [(gu64SliceTy, .slicePtr p len),
       (.range gu64UsizeTy,
        .range (UInt64.ofNat (i * 8)) (UInt64.ofNat ((i + 1) * 8)))]
      gu64SliceTy with
    | .ok v _ => some v
    | .panicked => none
    | .fault _ => none) = _
  rw [gu64_sub_call hCM hRef hLoLe hLen, hDiff]
  rfl

private theorem gu64Try_eval (hCM : validCallerMemory cm = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared (.slice u8Ty)
      (.slicePtr p len) = .ok ())
    (hLen : (i + 1) * 8 ≤ len.toNat) {aid : AllocId} {raw : List UInt8}
    (hAid : p.allocId = some aid) (hRawLen : raw.length = 8)
    (hOff : (gu64SubPtr p i).offsetBytes.toNat = p.offsetBytes.toNat + i * 8)
    (hLoad : loadIndirectV2 (entryMemoryWithCaller cm) (.array u8Ty 8)
      ⟨aid, p.offsetBytes.toNat + i * 8⟩ =
      .ok (some (.array (u8ValsOfList raw)))) :
    gu64Try.evalInMem [.slicePtr p len, gu64Usz i] cm =
      some (.adtVal 0 (.tuple [.array (u8ValsOfList raw)])) := by
  have hS : gu64Sub.evalFrom [.slicePtr p len, gu64Usz i]
      (entryMemoryWithCaller cm) =
      some (.slicePtr (gu64SubPtr p i) (UInt64.ofNat 8)) :=
    gu64Sub_eval p len i cm hCM hRef hLen
  have hVs : evalSymValsV2From [.slicePtr p len, gu64Usz i]
      (entryMemoryWithCaller cm) [gu64Sub] =
      some [.slicePtr (gu64SubPtr p i) (UInt64.ofNat 8)] := by
    dsimp only [evalSymValsV2From, List.foldr]
    rw [hS]
  have hLoad' : loadIndirectV2 (entryMemoryWithCaller cm) (.array u8Ty 8)
      ⟨aid, (gu64SubPtr p i).offsetBytes.toNat⟩ =
      .ok (some (.array (u8ValsOfList raw))) := by
    rw [hOff]; exact hLoad
  change (SymValV2.coreCallVal .entry (.arrayTryFromSlice u8Ty 8)
    [gu64SliceTy] [gu64Sub] gu64ResTy).evalFrom _ (entryMemoryWithCaller cm) = _
  rw [SymValV2.evalFrom_coreCallVal]
  change (match evalSymValsV2From [.slicePtr p len, gu64Usz i]
      (entryMemoryWithCaller cm) [gu64Sub] with
    | none => none
    | some vs => valCoreCallMem? (entryMemoryWithCaller cm)
        (.arrayTryFromSlice u8Ty 8) [gu64SliceTy] vs gu64ResTy) = _
  rw [hVs]
  change (match execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.arrayTryFromSlice u8Ty 8)
      [(gu64SliceTy, .slicePtr (gu64SubPtr p i) (UInt64.ofNat 8))]
      gu64ResTy with
    | .ok v _ => some v
    | .panicked => none
    | .fault _ => none) = _
  rw [gu64_try_call _ _ _ aid _ (gu64_sub_ref p len i cm hCM hRef hLen) rfl hAid
    hLoad' (checkValV2_array_u8ValsOfList raw 8 hRawLen)]

end

private theorem gu64_le_eval {raw : List UInt8} (hRawLen : raw.length = 8) :
    valIntFromBytes? .little .i64 false (.array (u8ValsOfList raw)) =
      some (gu64LeVal raw) := by
  change (if Nat.beq (u8ValsOfList raw).length 8 then
      match byteArrayVals? (u8ValsOfList raw) with
      | some bs => some (Val.scalar ⟨.i64, false,
          truncateBits .i64 (BitVec.ofNat 128 (decodeUInt .little bs))⟩)
      | none => none
    else none) = _
  rw [u8ValsOfList_length, hRawLen, ite_bool_true (rfl : Nat.beq 8 8 = true),
    gu64_byteArrayVals]
  rfl

private theorem gu64_le_check (raw : List UInt8) :
    checkValV2 (gu64LeVal raw) u64Ty = true :=
  checkValV2_int_iff.mpr ⟨_, rfl, truncateBits_idem .i64 _⟩

private theorem gu64_refs_arr (m : MemoryState) :
    ∀ raw : List UInt8, refsValidInMemArray m u8Ty (u8ValsOfList raw) = true
  | [] => rfl
  | b :: rest => by
    change (refsValidInMem m u8Ty (.scalar (mkUint .i8 b.toNat)) &&
      refsValidInMemArray m u8Ty (u8ValsOfList rest)) = true
    rw [gu64_refs_arr m rest]
    rfl

/-- `get_u64(data, i)` returns `u64::from_le_bytes` of the eight bytes at
`data[i * 8..(i + 1) * 8]` whenever `(i + 1) * 8 ≤ data.len()`, by the
symbolic tree of `canary_get_u64_tree` and the soundness of symbolic execution
(`symExecV2_exact_of_tree`): every obligation holds, so neither the indexing
panic nor the `unwrap` panic is reachable. -/
theorem canary_get_u64_verified (q : Query) (p : PtrVal) (len : UInt64)
    (i : Nat)
    (hValid : ValidEntryArgsV2 getU64Body q)
    (hArgs : q.args = [.slicePtr p len, gu64Usz i])
    (hLen : (i + 1) * 8 ≤ len.toNat) :
    ∃ (aid : AllocId) (raw : List UInt8),
      p.allocId = some aid ∧ raw.length = 8 ∧
      loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.array u8Ty 8)
        ⟨aid, p.offsetBytes.toNat + i * 8⟩ =
        .ok (some (.array (u8ValsOfList raw))) ∧
      WellFormedV2 (entryProgForBody getU64Prog 0) q ∧
      BehaviorV2 (entryProgForBody getU64Prog 0) q
        (.returned ⟨gu64LeVal raw, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody getU64Prog 0) q
        (fun o => o = .returned ⟨gu64LeVal raw, q.callerMem⟩) := by
  let ⟨hCM, _, hRefs, _⟩ := hValid
  have hRefs' : refsValidInMemList (entryMemoryWithCaller q.callerMem)
      [gu64SliceTy, gu64UsizeTy] [.slicePtr p len, gu64Usz i] = true := by
    rw [← hArgs]; exact hRefs
  have hRef : refValidInMem (entryMemoryWithCaller q.callerMem) .shared
      (.slice u8Ty) (.slicePtr p len) = .ok () := by
    dsimp only [refsValidInMemList, refsValidInMem, gu64SliceTy] at hRefs'
    cases hR : refValidInMem (entryMemoryWithCaller q.callerMem) .shared
        (.slice u8Ty) (.slicePtr p len) with
    | error k => rw [hR] at hRefs'; cases hRefs'
    | ok u => cases u; rfl
  let ⟨hI, hI1, hLo, hHi, _, _⟩ := gu64_bounds hLen
  let ⟨aid, raw, hAid, hRawLen, hOff, hLoad⟩ :=
    gu64_sub_load p len i q.callerMem hCM hRef hLen
  have hArgLen : ∀ k, k < getU64Body.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    rw [hArgs]
    cases k with
    | zero => exact ⟨_, rfl⟩
    | succ k1 =>
      cases k1 with
      | zero => exact ⟨_, rfl⟩
      | succ k2 =>
        exact False.elim (Nat.not_lt_zero k2
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  have hEvA0 : (SymValV2.arg 0).evalInMem q.args q.callerMem =
      some (.slicePtr p len) := by rw [hArgs]; rfl
  have hEvA1 : (SymValV2.arg 1).evalInMem q.args q.callerMem =
      some (gu64Usz i) := by rw [hArgs]; rfl
  have hEvLo : gu64Lo.evalInMem q.args q.callerMem =
      some (gu64Usz (i * 8)) := by
    rw [hArgs]; exact gu64Lo_eval p len i q.callerMem hLen
  have hEvSucc : gu64Succ.evalInMem q.args q.callerMem =
      some (gu64Usz (i + 1)) := by
    rw [hArgs]; exact gu64Succ_eval p len i q.callerMem hLen
  have hEvHi : gu64Hi.evalInMem q.args q.callerMem =
      some (gu64Usz ((i + 1) * 8)) := by
    rw [hArgs]; exact gu64Hi_eval p len i q.callerMem hLen
  have hEvRange : gu64Range.evalInMem q.args q.callerMem =
      some (.range (UInt64.ofNat (i * 8)) (UInt64.ofNat ((i + 1) * 8))) := by
    rw [hArgs]; exact gu64Range_eval p len i q.callerMem hLen
  have hEvSub : gu64Sub.evalInMem q.args q.callerMem =
      some (.slicePtr (gu64SubPtr p i) (UInt64.ofNat 8)) := by
    rw [hArgs]; exact gu64Sub_eval p len i q.callerMem hCM hRef hLen
  have hEvTry : gu64Try.evalInMem q.args q.callerMem =
      some (.adtVal 0 (.tuple [.array (u8ValsOfList raw)])) := by
    rw [hArgs]
    exact gu64Try_eval p len i q.callerMem hCM hRef hLen hAid hRawLen hOff hLoad
  have hEvArr : gu64Arr.evalInMem q.args q.callerMem =
      some (.array (u8ValsOfList raw)) := by
    change (match gu64Try.evalInMem q.args q.callerMem with
      | some v => valResultOkPayload? v
      | none => none) = _
    rw [hEvTry]
    rfl
  have hEvOut : gu64Out.evalInMem q.args q.callerMem =
      some (gu64LeVal raw) := by
    change (match gu64Arr.evalInMem q.args q.callerMem with
      | some v => valIntFromBytes? .little .i64 false v
      | none => none) = _
    rw [hEvArr]
    exact gu64_le_eval hRawLen
  have hSliceChk : checkValV2 (.slicePtr p len) gu64SliceTy = true := by
    have h := hValid.2.1
    rw [hArgs] at h
    exact ((Bool.and_eq_true _ _).mp h).1
  have hSubChk : checkValV2 (.slicePtr (gu64SubPtr p i) (UInt64.ofNat 8))
      gu64SliceTy = true := by
    have hPW : p.width = .isize := by
      let ⟨p0, l0, hEq, hW⟩ := checkValV2_slicePtr_iff.mp hSliceChk
      injection hEq with hP hL
      rw [hP]
      exact hW
    exact checkValV2_slicePtr_iff.mpr ⟨_, _, rfl, hPW⟩
  have hArrChk : checkValV2 (.array (u8ValsOfList raw)) gu64ArrTy = true :=
    checkValV2_array_u8ValsOfList raw 8 hRawLen
  have hTryChk : checkValV2 (.adtVal 0 (.tuple [.array (u8ValsOfList raw)]))
      gu64ResTy = true := by
    change (checkValV2 (.array (u8ValsOfList raw)) gu64ArrTy && true) = true
    rw [hArrChk]
    rfl
  have hSubRef := gu64_sub_ref p len i q.callerMem hCM hRef hLen
  have hArrRefs : refsValidInMem (entryMemoryWithCaller q.callerMem) gu64ArrTy
      (.array (u8ValsOfList raw)) = true :=
    gu64_refs_arr (entryMemoryWithCaller q.callerMem) raw
  have h8 : (8 : Nat) < Nat.pow 2 64 := by decide
  refine ⟨aid, raw, hAid, hRawLen, hLoad, ?_⟩
  exact symExecV2_exact_of_tree
    (p := getU64Prog) (defId := 0) (body := getU64Body) (q := q)
    (out := .returned ⟨gu64LeVal raw, q.callerMem⟩)
    (onCutBlock := fun _ _ _ => False)
    (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hValid rfl hArgLen canary_get_u64_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    (SymTreeHoldsV2.ret_entry
      ⟨⟨_, _, rfl, hEvA0, hRef⟩,
        ⟨_, hEvA0, hSliceChk⟩,
        ⟨_, hEvA1, gu64_checkUsz hI⟩,
        ⟨_, rfl, gu64_checkUsz h8⟩,
        ⟨_, hEvLo, gu64_checkUsz hLo⟩,
        ⟨_, hEvA1, gu64_checkUsz hI⟩,
        ⟨_, hEvSucc, gu64_checkUsz hI1⟩,
        ⟨_, rfl, gu64_checkUsz h8⟩,
        ⟨_, hEvHi, gu64_checkUsz hHi⟩,
        ⟨_, hEvRange, rfl⟩,
        ⟨_, hEvSub, hSubChk⟩,
        ⟨_, _, rfl, hEvSub, hSubRef⟩,
        ⟨_, hEvSub, hSubChk⟩,
        ⟨_, hEvTry, hTryChk⟩,
        ⟨_, _, rfl, hEvArr, hArrRefs⟩,
        ⟨_, hEvArr, hArrChk⟩,
        ⟨_, hEvArr, hArrChk⟩,
        ⟨_, hEvOut, gu64_le_check raw⟩, trivial⟩
      hCM hEvOut rfl rfl rfl)

end Anneal.MirSymExec.V2.Canaries

end
