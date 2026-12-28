-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.Simd.Layout
public import Anneal.Simd.Codec
public import Anneal.Simd.Neon

public section

namespace Anneal.Simd.Canaries

open Trusted.MirAst Trusted.MirSemantics Anneal.Simd

/-!
# Decoupled End-to-End SIMD Canaries (`Anneal.Simd.Canaries`)

Positive and single-cause negative kernel-checked witnesses exercising
`MirTy.simd`, `CoreCallOp.{simdSplat, simdFromArray, simdToArray}`, the
lane-wise `CoreCallOp.simd{Add, ..., Ge}` intrinsics,
`layoutOfTyV2`, `evalPtrToPtrCastV2`, `encodeValV2`/`decodeValV2`,
`evalTransmuteV2`, and `memZeroed` purely by kernel `rfl` reduction.
-/

@[expose] def simdU32x4 : MirTy := portableSimdTy (.int .i32 false) 4 4

@[expose] def simdU32x3Packed : MirTy := portableSimdTy (.int .i32 false) 3 2

@[expose] def u32Val (n : Nat) : Val :=
  .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩

@[expose] def i32Val (n : Nat) : Val :=
  .scalar ⟨.i32, true, BitVec.ofNat 128 n⟩

@[expose] def u8Ptr : PtrVal := ⟨some 1, 0, .isize⟩

/-! ## 1. Positive Canaries: `zerocopy` `KnownLayout` Pointer Casts -/

/-- Pointer casts `*mut u8 -> *mut T` succeed identically for all 10
`google/zerocopy --cfg feature="simd"` `x86_64` vector types (matching
`KnownLayout::raw_from_ptr_len`'s `bytes.cast::<Self>()`). -/
theorem canary_zerocopy_x86_64_simd_ptr_casts :
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m128Ty) = .ok (.ptr u8Ptr) ∧
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m128dTy) = .ok (.ptr u8Ptr) ∧
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m128iTy) = .ok (.ptr u8Ptr) ∧
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m256Ty) = .ok (.ptr u8Ptr) ∧
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m256dTy) = .ok (.ptr u8Ptr) ∧
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m256iTy) = .ok (.ptr u8Ptr) ∧
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m512Ty) = .ok (.ptr u8Ptr) ∧
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m512dTy) = .ok (.ptr u8Ptr) ∧
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m512iTy) = .ok (.ptr u8Ptr) ∧
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m512bhTy) = .ok (.ptr u8Ptr) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Positive Canaries: Portable SIMD Ops, Codec & Transmute -/

/-- `Simd<u32, 4>` and packed `Simd<u32, 3>` admit `layoutOfTyV2`, `simdSplat`,
`simdFromArray`, `simdToArray`, byte encode/decode round-trip, `memZeroed`, and
transmutes with `[u32; 4]` / `[u8; 16]`. -/
theorem canary_portable_simd_ops_and_codec :
    let v4 := Val.array [u32Val 0x04030201, u32Val 0x08070605,
      u32Val 0x0c0b0a09, u32Val 0x100f0e0d]
    let v3 := Val.array [u32Val 7, u32Val 7, u32Val 7]
    layoutOfTyV2 simdU32x4 = some ⟨16, 4⟩ ∧
    layoutOfTyV2 simdU32x3Packed = some ⟨12, 2⟩ ∧
    execCoreCallOp MemoryState.empty (.simdSplat simdU32x3Packed)
      [(.int .i32 false, u32Val 7)] simdU32x3Packed = .ok v3 ∧
    execCoreCallOp MemoryState.empty (.simdFromArray simdU32x4)
      [(.array (.int .i32 false) 4, v4)] simdU32x4 = .ok v4 ∧
    execCoreCallOp MemoryState.empty (.simdToArray simdU32x4)
      [(simdU32x4, v4)] (.array (.int .i32 false) 4) = .ok v4 ∧
    (match encodeValV2 .little simdU32x4 v4 with
      | .ok bs => decodeValV2 .little simdU32x4 bs = .ok (some v4)
      | .error _ => False) ∧
    execCoreCallOp MemoryState.empty (.memZeroed simdU32x4) [] simdU32x4 =
      .ok (.array [u32Val 0, u32Val 0, u32Val 0, u32Val 0]) ∧
    evalTransmuteV2 MemoryState.empty simdU32x4 v4 (.array (.int .i32 false) 4) =
      .ok v4 ∧
    evalTransmuteV2 MemoryState.empty (.array (.int .i32 false) 4) v4 simdU32x4 =
      .ok v4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Float-lane SIMD (`__m128` = 4 × `f32`, preserving exact NaN bit patterns)
round-trips identically through `encodeValV2` / `decodeValV2` and transmutes to
`[f32; 4]`. -/
theorem canary_m128_float_bits_roundtrip :
    let nanBits : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 0x7fc00001⟩
    let oneBits : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 0x3f800000⟩
    let vec := Val.array [nanBits, oneBits, nanBits, oneBits]
    (match encodeValV2 .little m128Ty vec with
      | .ok bs => decodeValV2 .little m128Ty bs = .ok (some vec)
      | .error _ => False) ∧
    evalTransmuteV2 MemoryState.empty m128Ty vec (.array (.float .f32) 4) =
      .ok vec :=
  ⟨rfl, rfl⟩

/-! ## 3. Single-Cause Negative Fail-Closed Canaries -/

/-- Single-cause rejections for invalid SIMD descriptors, uninitialized bytes,
mismatched lane counts, and mistyped `CoreCallOp` arguments. -/
theorem canary_simd_negative_fail_closed :
    let zeroLanes : MirTy := .simd (.int .i32 false) 0 2
    let tooManyLanes : MirTy := .simd (.int .i8 false) 32769 0
    let padded3x4 : MirTy := .simd (.int .i32 false) 3 4
    let underAligned : MirTy := .simd (.int .i32 false) 4 1
    let overAligned : MirTy := .simd (.int .i8 false) 16 30
    let uninit16 : List AllocByte :=
      .uninit :: List.replicate 15 (AllocByte.init 0 none)
    let short15 : List AllocByte := List.replicate 15 (AllocByte.init 0 none)
    layoutOfTyV2 zeroLanes = none ∧
    layoutOfTyV2 tooManyLanes = none ∧
    layoutOfTyV2 padded3x4 = none ∧
    layoutOfTyV2 underAligned = none ∧
    layoutOfTyV2 overAligned = none ∧
    decodeValV2 .little simdU32x4 uninit16 = .ok none ∧
    decodeValV2 .little simdU32x4 short15 = .error .unsupported ∧
    checkValV2 (.array [u32Val 1, u32Val 2, u32Val 3]) simdU32x4 = false ∧
    execCoreCallOp MemoryState.empty (.simdSplat simdU32x4)
      [(.int .i32 true, i32Val 1)] simdU32x4 = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.simdFromArray simdU32x4)
      [(.array (.int .i32 false) 3, .array [u32Val 1, u32Val 2, u32Val 3])]
      simdU32x4 = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Lane-wise `core::intrinsics::simd` Binary Intrinsics -/

@[expose] def simdI32x4 : MirTy := portableSimdTy (.int .i32 true) 4 4

@[expose] def u32x4Val (a b c d : Nat) : Val :=
  .array [u32Val a, u32Val b, u32Val c, u32Val d]

@[expose] def i32x4Val (a b c d : Nat) : Val :=
  .array [i32Val a, i32Val b, i32Val c, i32Val d]

/-- Run the lane-wise intrinsic `op` on two operands of vector type `ty`. -/
@[expose] noncomputable def simdBin (op : CoreCallOp) (ty : MirTy) (l r : Val)
    (dstTy : MirTy) : Except FaultKind Val :=
  execCoreCallOp MemoryState.empty op [(ty, l), (ty, r)] dstTy

/-- Integer lanes use wrapping `simd_{add, sub, mul}`, truncating signed
`simd_{div, rem}`, arithmetic `simd_shr` on signed lanes, and bitwise
`simd_{and, or, xor}`, matching `Miri.Interpreter.IntrinsicSimd.eval`. Signed
`i32` lanes are written as their 32-bit two's-complement patterns
(`0xFFFFFFF9` is `-7`). -/
theorem canary_simd_lanewise_arith_bitwise_shift :
    simdBin (.simdAdd simdU32x4) simdU32x4 (u32x4Val 0xFFFFFFFF 1 2 3)
      (u32x4Val 1 1 1 1) simdU32x4 = .ok (u32x4Val 0 2 3 4) ∧
    simdBin (.simdSub simdU32x4) simdU32x4 (u32x4Val 0 5 6 7)
      (u32x4Val 1 1 1 1) simdU32x4 = .ok (u32x4Val 0xFFFFFFFF 4 5 6) ∧
    simdBin (.simdMul simdU32x4) simdU32x4 (u32x4Val 0x80000000 3 0 1)
      (u32x4Val 2 3 9 1) simdU32x4 = .ok (u32x4Val 0 9 0 1) ∧
    simdBin (.simdDiv simdI32x4) simdI32x4
      (i32x4Val 0xFFFFFFF9 7 9 100) (i32x4Val 2 0xFFFFFFFE 3 10) simdI32x4 =
      .ok (i32x4Val 0xFFFFFFFD 0xFFFFFFFD 3 10) ∧
    simdBin (.simdRem simdI32x4) simdI32x4
      (i32x4Val 0xFFFFFFF9 7 9 100) (i32x4Val 2 0xFFFFFFFE 3 7) simdI32x4 =
      .ok (i32x4Val 0xFFFFFFFF 1 0 2) ∧
    simdBin (.simdShl simdU32x4) simdU32x4 (u32x4Val 1 1 3 0xFFFFFFFF)
      (u32x4Val 31 0 2 4) simdU32x4 =
      .ok (u32x4Val 0x80000000 1 12 0xFFFFFFF0) ∧
    simdBin (.simdShr simdI32x4) simdI32x4 (i32x4Val 0xFFFFFFF8 8 0x80000000 1)
      (i32x4Val 1 1 31 0) simdI32x4 =
      .ok (i32x4Val 0xFFFFFFFC 4 0xFFFFFFFF 1) ∧
    simdBin (.simdShr simdU32x4) simdU32x4 (u32x4Val 0xFFFFFFF8 8 0x80000000 1)
      (u32x4Val 1 1 31 0) simdU32x4 = .ok (u32x4Val 0x7FFFFFFC 4 1 1) ∧
    simdBin (.simdAnd simdU32x4) simdU32x4 (u32x4Val 0xF0 0xFF 0 1)
      (u32x4Val 0x3C 0x0F 7 1) simdU32x4 = .ok (u32x4Val 0x30 0x0F 0 1) ∧
    simdBin (.simdOr simdU32x4) simdU32x4 (u32x4Val 0xF0 0xFF 0 1)
      (u32x4Val 0x3C 0x0F 7 1) simdU32x4 = .ok (u32x4Val 0xFC 0xFF 7 1) ∧
    simdBin (.simdXor simdU32x4) simdU32x4 (u32x4Val 0xF0 0xFF 0 1)
      (u32x4Val 0x3C 0x0F 7 1) simdU32x4 = .ok (u32x4Val 0xCC 0xF0 7 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Comparisons return `!0` (all ones) for true and `0` for false in a signed
or unsigned mask vector with the operand's lane width, and compare signed
lanes as signed integers (`-1 < 1`) and unsigned lanes as unsigned
(`0xFFFFFFFF > 1`). -/
theorem canary_simd_lanewise_comparison_masks :
    let l := u32x4Val 0xFFFFFFFF 1 2 3
    let r := u32x4Val 1 1 3 2
    simdBin (.simdEq simdU32x4) simdU32x4 l r simdI32x4 =
      .ok (i32x4Val 0 0xFFFFFFFF 0 0) ∧
    simdBin (.simdNe simdU32x4) simdU32x4 l r simdI32x4 =
      .ok (i32x4Val 0xFFFFFFFF 0 0xFFFFFFFF 0xFFFFFFFF) ∧
    simdBin (.simdLt simdU32x4) simdU32x4 l r simdI32x4 =
      .ok (i32x4Val 0 0 0xFFFFFFFF 0) ∧
    simdBin (.simdLt simdI32x4) simdI32x4 (i32x4Val 0xFFFFFFFF 1 2 3)
      (i32x4Val 1 1 3 2) simdI32x4 = .ok (i32x4Val 0xFFFFFFFF 0 0xFFFFFFFF 0) ∧
    simdBin (.simdLe simdU32x4) simdU32x4 l r simdI32x4 =
      .ok (i32x4Val 0 0xFFFFFFFF 0xFFFFFFFF 0) ∧
    simdBin (.simdGt simdU32x4) simdU32x4 l r simdI32x4 =
      .ok (i32x4Val 0xFFFFFFFF 0 0 0xFFFFFFFF) ∧
    simdBin (.simdGe simdU32x4) simdU32x4 l r simdU32x4 =
      .ok (u32x4Val 0xFFFFFFFF 0xFFFFFFFF 0 0xFFFFFFFF) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A zero divisor lane, signed `i32::MIN / -1` or `i32::MIN % -1`, and a shift
amount that is at least the lane width or negative are undefined behavior;
float lanes, a mask of another lane width, and an operand whose type is not
`ty` fail closed. -/
theorem canary_simd_lanewise_ub_and_fail_closed :
    simdBin (.simdDiv simdU32x4) simdU32x4 (u32x4Val 1 2 3 4)
      (u32x4Val 1 1 0 1) simdU32x4 = .error .undefined ∧
    simdBin (.simdRem simdU32x4) simdU32x4 (u32x4Val 1 2 3 4)
      (u32x4Val 1 0 1 1) simdU32x4 = .error .undefined ∧
    simdBin (.simdDiv simdI32x4) simdI32x4 (i32x4Val 0 0 0 0x80000000)
      (i32x4Val 1 1 1 0xFFFFFFFF) simdI32x4 = .error .undefined ∧
    simdBin (.simdRem simdI32x4) simdI32x4 (i32x4Val 0x80000000 0 0 0)
      (i32x4Val 0xFFFFFFFF 1 1 1) simdI32x4 = .error .undefined ∧
    simdBin (.simdShl simdU32x4) simdU32x4 (u32x4Val 1 1 1 1)
      (u32x4Val 0 1 32 1) simdU32x4 = .error .undefined ∧
    simdBin (.simdShr simdI32x4) simdI32x4 (i32x4Val 1 1 1 1)
      (i32x4Val 0 0xFFFFFFFF 1 1) simdI32x4 = .error .undefined ∧
    simdBin (.simdAdd m128Ty) m128Ty (u32x4Val 0 0 0 0) (u32x4Val 0 0 0 0)
      m128Ty = .error .unsupported ∧
    simdBin (.simdEq simdU32x4) simdU32x4 (u32x4Val 0 0 0 0)
      (u32x4Val 0 0 0 0) (.simd (.int .i16 true) 4 3) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.simdAdd simdU32x4)
      [(simdU32x4, u32x4Val 0 0 0 0), (simdI32x4, i32x4Val 0 0 0 0)]
      simdU32x4 = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## x86 integer intrinsics -/

@[expose] def i64Val (n : Nat) : Val :=
  .scalar ⟨.i64, true, BitVec.ofNat 128 n⟩

@[expose] def packed (lanes : List Nat) : Val := .array (lanes.map i64Val)

/-- The 64-bit constructors put the last argument in lane zero. Dword
broadcast repeats all 32 bits twice, even with the sign bit set. Capture
lowers the `setzero` intrinsics to `memZeroed`, which is zero in every lane. -/
theorem x86_constructors :
    execCoreCallOp MemoryState.empty (.x86SetEpi64 m256iTy)
      ([1, 2, 3, 4].map (fun n => (.int .i64 true, i64Val n)))
      m256iTy = .ok (packed [4, 3, 2, 1]) ∧
    execCoreCallOp MemoryState.empty (.x86SetEpi64 m512iTy)
      ([1, 2, 3, 4, 5, 6, 7, 8].map (fun n => (.int .i64 true, i64Val n)))
      m512iTy = .ok (packed [8, 7, 6, 5, 4, 3, 2, 1]) ∧
    execCoreCallOp MemoryState.empty (.x86Set1Epi32 m256iTy)
      [(.int .i32 true, i32Val 0x9E3779B1)] m256iTy =
      .ok (packed (List.replicate 4 0x9E3779B19E3779B1)) ∧
    execCoreCallOp MemoryState.empty (.memZeroed m256iTy) [] m256iTy =
      .ok (packed (List.replicate 4 0)) ∧
    execCoreCallOp MemoryState.empty (.memZeroed m512iTy) [] m512iTy =
      .ok (packed (List.replicate 8 0)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- High halves are discarded before unsigned multiplication. The logical
shift does not sign extend. A shift of 64 zeros every lane. -/
theorem x86_bit_operations :
    let v := packed [0xFFFFFFFFFFFFFFFF, 0x8000000000000001, 0x100000003, 5]
    simdBin (.x86MulEpu32 m256iTy) m256iTy v
      (packed [0xFFFFFFFF, 0xFFFFFFFF00000002, 0x100000004, 7]) m256iTy =
        .ok (packed [0xFFFFFFFE00000001, 2, 12, 35]) ∧
    execCoreCallOp MemoryState.empty (.x86SrliEpi64 m256iTy 47)
      [(m256iTy, v)] m256iTy = .ok (packed [0x1FFFF, 0x10000, 0, 0]) ∧
    execCoreCallOp MemoryState.empty (.x86SlliEpi64 m256iTy 32)
      [(m256iTy, v)] m256iTy =
      .ok (packed [0xFFFFFFFF00000000, 0x100000000, 0x300000000, 0x500000000]) ∧
    execCoreCallOp MemoryState.empty (.x86SrliEpi64 m256iTy 64)
      [(m256iTy, v)] m256iTy = .ok (packed [0, 0, 0, 0]) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The two xxh3 masks select independently within each 128-bit block. -/
theorem x86_shuffle_blocks :
    let x := packed [0x200000001, 0x400000003, 0x600000005, 0x800000007]
    let y := packed [1, 2, 3, 4, 5, 6, 7, 8]
    execCoreCallOp MemoryState.empty (.x86ShuffleEpi32 m256iTy 49)
      [(m256iTy, x)] m256iTy =
      .ok (packed [0x100000002, 0x100000004, 0x500000006, 0x500000008]) ∧
    execCoreCallOp MemoryState.empty (.x86ShuffleEpi32 m512iTy 78)
      [(m512iTy, y)] m512iTy = .ok (packed [2, 1, 4, 3, 6, 5, 8, 7]) :=
  ⟨rfl, rfl⟩

theorem x86_reject_malformed :
    let v := packed [1, 2, 3, 4]
    execCoreCallOp MemoryState.empty (.x86SlliEpi64 m256iTy 256)
      [(m256iTy, v)] m256iTy = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.x86ShuffleEpi32 m256iTy 78)
      [(m256iTy, packed [1, 2])] m256iTy = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.x86Set1Epi32 m256iTy)
      [(.int .i32 true, i32Val 0x100000000)] m256iTy = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.x86SetEpi64 m256iTy)
      [(.int .i64 true, i64Val 1)] m256iTy = .error .unsupported ∧
    simdBin (.x86MulEpu32 m256iTy) m256iTy v v m512iTy = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

@[expose] def vectorMem (n : Nat) (mu : Mutability) : MemoryState :=
  { allocations := [⟨1, 0, mu, List.replicate n (.init 0), true⟩]
    nextAllocId := 2 }

/-- Start one byte into a byte-aligned allocation. Both widths require
the complete access range and stores require write permission. -/
theorem x86_unaligned_access :
    let p := Val.ptr ⟨some 1, 1, .isize⟩
    let m := vectorMem 33 .mut
    let v := packed [1, 2, 3, 4]
    execCoreCallOp m (.ptrReadUnaligned .shared m256iTy)
      [(.rawPtr .shared m256iTy, p)] m256iTy = .ok (packed [0, 0, 0, 0]) ∧
    execCoreCallOp (vectorMem 65 .shared) (.ptrReadUnaligned .shared m512iTy)
      [(.rawPtr .shared m512iTy, p)] m512iTy = .ok (packed (List.replicate 8 0)) ∧
    execCoreCallOp (vectorMem 64 .mut) (.ptrReadUnaligned .shared m512iTy)
      [(.rawPtr .shared m512iTy, p)] m512iTy = .error .undefined ∧
    (match execCoreCallWithMemOutcome m (.ptrWriteUnaligned m256iTy)
      [(.rawPtr .mut m256iTy, p), (m256iTy, v)] .unit with
     | .ok .unit m' => execCoreCallOp m' (.ptrReadUnaligned .shared m256iTy)
         [(.rawPtr .shared m256iTy, p)] m256iTy
     | _ => .error .unsupported) = .ok v ∧
    execCoreCallWithMemOutcome (vectorMem 32 .mut) (.ptrWriteUnaligned m256iTy)
      [(.rawPtr .mut m256iTy, p), (m256iTy, v)] .unit = .fault .undefined ∧
    execCoreCallWithMemOutcome (vectorMem 65 .shared) (.ptrWriteUnaligned m512iTy)
      [(.rawPtr .mut m512iTy, p), (m512iTy, packed (List.replicate 8 1))] .unit =
      .fault .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The stripe loop moves the accumulator out of a nested zip, then
copies the data and secret. Moving twice or reading the containing pair
after the move must fail. -/
theorem x86_nested_zip_projections :
    let acc := MirTy.ref .mut (.array (.int .i64 false) 4)
    let bytes := MirTy.ref .shared (.array (.int .i8 false) 32)
    let pair := MirTy.tuple [acc, bytes]
    let item := MirTy.tuple [pair, bytes]
    let a := Val.ptr ⟨some 1, 0, .isize⟩
    let b := Val.ptr ⟨some 2, 0, .isize⟩
    let c := Val.ptr ⟨some 3, 0, .isize⟩
    let init := LocalSlot.immediate (some (.optionVal (some (.tuple [.tuple [a, b], c]))))
    let moved := LocalSlot.partialTuple [none, some c, none, some b]
    let read := fun slot isMove path =>
      readPlaceV2 [.option item] [slot] MemoryState.empty isMove
        ⟨0, .downcast 1 :: .field 0 item :: path⟩
    read init true [.field 0 pair, .field 0 acc] =
      .ok (acc, some a, [moved], MemoryState.empty) ∧
    read moved false [.field 0 pair, .field 1 bytes] =
      .ok (bytes, some b, [moved], MemoryState.empty) ∧
    read moved false [.field 1 bytes] =
      .ok (bytes, some c, [moved], MemoryState.empty) ∧
    read moved true [.field 0 pair, .field 0 acc] = .error .undefined ∧
    read moved false [.field 0 pair] = .error .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## NEON registers -/

open Anneal.Simd.Neon in
/-- One round of each NEON kernel on fixed words. The data words are
`0x0706050403020100` and `0x0f0e0d0c0b0a0908`, so a wrong byte or lane order
changes the result. The first sum wraps. -/
theorem neon_rounds :
    let a := (0xffffffffffffffff, 2)
    let x := (0x0706050403020100, 0x0f0e0d0c0b0a0908)
    let k := (0, 0x0000000100000000)
    let m := MemoryState.empty
    accumulate m (pair a) (bytes x) (bytes k) =
        .ok (pair (0x0f232d2e27170d07, 0x07ac36a80b69de6a)) ∧
      scramble m (pair a) (bytes k) =
        .ok (pair (0xfffec3910c9e0000, 0x9e3779b23c6ef362)) :=
  ⟨rfl, rfl⟩

open Anneal.Simd.Neon in
/-- `vextq_u64::<1>` is not symmetric. Signed lanes, a `u8x16` operand in
place of the `u64x2` one, and shift counts outside the range of the intrinsic
are refused. -/
theorem neon_refusals :
    let m := MemoryState.empty
    let a := pair (1, 2)
    let i64x2 := MirTy.simd (.int .i64 true) 2 4
    let signed := Val.array [.scalar ⟨.i64, true, 1⟩, .scalar ⟨.i64, true, 2⟩]
    let one := fun op ty v dst => execCoreCallOp m op [(ty, v)] dst
    execCoreCallOp m (.neonExtU64 1) [(u64x2, a), (u64x2, pair (3, 4))]
      u64x2 = .ok (pair (2, 3)) ∧
    execCoreCallOp m (.neonExtU64 2) [(u64x2, a), (u64x2, a)] u64x2 =
      .error .unsupported ∧
    one .neonMovnU64 i64x2 signed u32x2 = .error .unsupported ∧
    one .neonMovnU64 u64x2 signed u32x2 = .error .unsupported ∧
    one .neonMovnU64 u8x16 (bytes (1, 2)) u32x2 = .error .unsupported ∧
    one (.neonShrnU64 0) u64x2 a u32x2 = .error .unsupported ∧
    one (.neonShrnU64 33) u64x2 a u32x2 = .error .unsupported ∧
    one (.neonShrU64 64) u64x2 a u64x2 = .ok (pair (0, 0)) ∧
    one (.neonShrU64 65) u64x2 a u64x2 = .error .unsupported ∧
    one (.neonShlU64 64) u64x2 a u64x2 = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open Anneal.Simd.Neon in
/-- One step of the two-pair block accumulator with a zero secret. The
second pair needs a product wider than 32 bits and a wrapping sum. The
input words are swapped only after the products have accumulated. -/
theorem neon_block_pairs :
    let run := execCoreCallOp MemoryState.empty
    let a := u32x4Val 1 2 3 4
    let b := u32x4Val 0xffffffff 6 7 8
    let lo := u32x4Val 1 3 0xffffffff 7
    let hi := u32x4Val 2 4 6 8
    let x := (0x00000006ffffffff, 0x0000000800000007)
    let swapped := pair (x.2, x.1)
    let products := pair (0x60000000a, 55)
    run (.simdSplat u64x2) [(.int .i64 false, .scalar ⟨.i64, false, 0⟩)]
      u64x2 = .ok (pair (0, 0)) ∧
    run .neonReinterpretU32U8 [(u8x16, bytes x)] simdU32x4 = .ok b ∧
    run .neonUzp1U32 [(simdU32x4, a), (simdU32x4, b)] simdU32x4 = .ok lo ∧
    run .neonUzp2U32 [(simdU32x4, a), (simdU32x4, b)] simdU32x4 = .ok hi ∧
    run .neonGetLowU32 [(simdU32x4, lo)] u32x2 = .ok (half (1, 3)) ∧
    run .neonGetLowU32 [(simdU32x4, hi)] u32x2 = .ok (half (2, 4)) ∧
    run .neonMlalU32 [(u64x2, pair (11, 13)), (u32x2, half (1, 3)),
      (u32x2, half (2, 4))] u64x2 = .ok (pair (13, 25)) ∧
    run .neonMlalHighU32 [(u64x2, pair (16, 0xffffffffffffffff)),
      (simdU32x4, lo), (simdU32x4, hi)] u64x2 = .ok products ∧
    run (.neonExtU64 1) [(u64x2, pair x), (u64x2, pair x)] u64x2 =
      .ok swapped ∧
    run (.simdAdd u64x2) [(u64x2, products), (u64x2, swapped)] u64x2 =
      .ok (pair (0xe00000011, 0x700000036)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open Anneal.Simd.Neon in
/-- On big-endian AArch64, unzip starts with the second operand and
`vmlal_high_u32` multiplies the first two lanes of each operand. -/
theorem neon_big_endian :
    let m := MemoryState.empty
    let target := CaptureTarget.aarch64BeUnknownLinuxGnu
    let run := @execCoreCallOpWithMemOutcome (targetByteOrder target) target.layoutProfile m
    let a := (simdU32x4, u32x4Val 1 2 3 4)
    let b := (simdU32x4, u32x4Val 5 6 7 8)
    let x := bytes (0x0706050403020100, 0x0f0e0d0c0b0a0908)
    run .neonReinterpretU32U8 [(u8x16, x)] simdU32x4 =
      .ok (u32x4Val 0x00010203 0x04050607 0x08090a0b 0x0c0d0e0f) m ∧
    run .neonUzp1U32 [a, b] simdU32x4 = .ok (u32x4Val 6 8 2 4) m ∧
    run .neonUzp2U32 [a, b] simdU32x4 = .ok (u32x4Val 5 7 1 3) m ∧
    run .neonGetLowU32 [a] u32x2 = .ok (half (3, 4)) m ∧
    run .neonMlalHighU32 [(u64x2, pair (11, 13)), a, b] u64x2 =
      .ok (pair (16, 25)) m :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

open Anneal.Simd.Neon in
/-- All five operations require NEON. Check the exact signatures and the
validity of lanes even when the operation discards them. -/
theorem neon_block_refusals :
    let run := execCoreCallOp MemoryState.empty
    let a := (simdU32x4, u32x4Val 1 2 3 4)
    let bad := Val.array [i32Val 1, u32Val 2, u32Val 3, u32Val 4]
    let ops := [CoreCallOp.neonReinterpretU32U8, .neonUzp1U32, .neonUzp2U32,
      .neonGetLowU32, .neonMlalHighU32]
    ops.all isNeonCoreCall = true ∧
    ops.all isPureValueCoreCallOpTb = true ∧
    run .neonReinterpretU32U8 [(u8x16, bytes (1, 2))] u64x2 =
      .error .unsupported ∧
    run .neonUzp1U32 [a, (simdI32x4, i32x4Val 1 2 3 4)] simdU32x4 =
      .error .unsupported ∧
    run .neonUzp2U32 [a] simdU32x4 = .error .unsupported ∧
    run .neonGetLowU32 [a] (.simd (.int .i32 false) 2 2) =
      .error .unsupported ∧
    run .neonMlalHighU32 [(u64x2, pair (1, 2)), a, (simdU32x4, bad)] u64x2 =
      .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.Simd.Canaries

end
