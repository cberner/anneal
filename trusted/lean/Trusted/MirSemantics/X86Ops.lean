-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
module
prelude
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.Memory

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

variable [tp : TargetLayoutProfile]

/-!
# x86 Intrinsics on Bytes and Masks (`Trusted.MirSemantics.X86Ops`)

The semantics of `X86Op`. These intrinsics view a vector as its bytes. x86 is
little-endian, so byte `i` is in lane `i / 8`, and a `transmute` between vector
types keeps every byte in its place. Only a program for an x86 target may call
one (`isX86CoreCall`).

Quotes that give only a file name are from rust-lang/rust
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, under
`library/stdarch/crates/core_arch/src/x86/`. "SDM" is the Intel 64 and IA-32
Architectures Software Developer's Manual, Volume 2 (December 2023). The quotes
from it are the "Operation" of the instruction.
-/

/-- The x86 vector storage types use signed i64 lanes. Each lane stores
the low 64 bits, even for logical shifts and unsigned products.
`mod.rs:59,192,309`:
> "pub struct __m128i(2 x i64);"
> "pub struct __m256i(4 x i64);"
> "pub struct __m512i(8 x i64);" -/
noncomputable def x86Lane (n : Nat) : Val :=
  .scalar ⟨.i64, true, BitVec.ofNat 128 (Nat.mod n (Nat.pow 2 64))⟩

/-- The number of lanes of each vector type. -/
noncomputable def x86LaneCount : X86Vector → Nat
  | .m128i => 2
  | .m256i => 4
  | .m512i => 8

/-- Each vector type is aligned to its size. Capture takes the lanes and the
alignment from the compiler, so a type that differs from this one is refused. -/
noncomputable def x86VectorTy : X86Vector → MirTy
  | .m128i => .simd (.int .i64 true) 2 4
  | .m256i => .simd (.int .i64 true) 4 5
  | .m512i => .simd (.int .i64 true) 8 6

/-- The argument types and the result type in the definitions that
`execX86OpV2` cites. `mod.rs:477`: "pub type __mmask64 = u64;" -/
noncomputable def x86Signature : X86Op → List MirTy × MirTy
  | .set1Epi8 v => ([.int .i8 true], x86VectorTy v)
  | .shuffleEpi8 v => ([x86VectorTy v, x86VectorTy v], x86VectorTy v)
  | .mm256AndnotSi256 | .mm256CmpeqEpi8 =>
    ([x86VectorTy .m256i, x86VectorTy .m256i], x86VectorTy .m256i)
  | .mm512BroadcastI32x4 => ([x86VectorTy .m128i], x86VectorTy .m512i)
  | .mm512MaskzMovEpi8 =>
    ([.int .i64 false, x86VectorTy .m512i], x86VectorTy .m512i)
  | .mm512Gf2p8affineEpi64Epi8 _ =>
    ([x86VectorTy .m512i, x86VectorTy .m512i], x86VectorTy .m512i)
  | .mm512MaskzLoaduEpi8 =>
    ([.int .i64 false, .rawPtr .shared (.int .i8 true)], x86VectorTy .m512i)
  | .mm512MaskStoreuEpi8 =>
    ([.rawPtr .mut (.int .i8 true), .int .i64 false, x86VectorTy .m512i], .unit)
  | .bextr2U32 => ([.int .i32 false, .int .i32 false], .int .i32 false)

/-- Whether `args` are well-formed values of the argument types of `op` and
`dstTy` is its result type. The immediate must fit into 8 bits, `gfni.rs:242`:
> "static_assert_uimm_bits!(B, 8);" -/
noncomputable def x86OpAdmitted (op : X86Op) (args : List (MirTy × Val))
    (dstTy : MirTy) : Bool :=
  MirTy.beqList (args.map Prod.fst) (x86Signature op).1 &&
    MirTy.beq dstTy (x86Signature op).2 &&
    args.all (fun a => checkValV2 a.2 a.1) &&
    (match op with
     | .mm512Gf2p8affineEpi64Epi8 imm => Nat.blt imm 256
     | _ => true)

/-- Whether `op` accesses memory. -/
noncomputable def x86OpAccessesMemory : X86Op → Bool
  | .mm512MaskzLoaduEpi8 | .mm512MaskStoreuEpi8 => true
  | _ => false

/-- Bit `i` of `n`. In a mask it stands for element `i` of the vector.
`library/core/src/intrinsics/simd/mod.rs:600`, about `simd_bitmask`:
> "On little endian, the least significant bit corresponds to the first vector
> element."

Line 650, about `simd_select_bitmask`:
> "The bitmask bit order matches `simd_bitmask`." -/
noncomputable def x86Bit (n i : Nat) : Nat :=
  Nat.mod (Nat.shiftRight n i) 2

/-- Byte `i` of the vector with the lanes `vs`. The callers check that every
lane is a 64-bit number and ask only for bytes that the vector has. -/
noncomputable def x86Byte (vs : List Val) (i : Nat) : Nat :=
  match getElem? vs (Nat.div i 8) with
  | some (.scalar lane) =>
    Nat.mod (Nat.shiftRight lane.bits.toNat (8 * Nat.mod i 8)) 256
  | _ => 0

/-- The vector of type `v` with the bytes `f 0`, `f 1`, and so on. -/
noncomputable def x86OfBytes (v : X86Vector) (f : Nat → Nat) : Val :=
  .array ((List.range (x86LaneCount v)).map (fun lane =>
    x86Lane ((List.range 8).foldl
      (fun n i => n + Nat.pow 256 i * f (8 * lane + i)) 0)))

/-- Byte `i` of `_mm_shuffle_epi8(a, b)` or a wider version of it.
`avx2.rs:2576-2585` describes the one for 256 bits:
> "for i in 0..16 {
>     // if the most significant bit of b is set,
>     // then the destination byte is set to 0.
>     if b[i] & 0x80 == 0u8 {
>         r[i] = a[(b[i] % 16) as usize];
>     }
>     if b[i + 16] & 0x80 == 0u8 {
>         r[i + 16] = a[(b[i + 16] % 16 + 16) as usize];
>     }
> }"

and `ssse3.rs:81-87` has the same loop for a single block. For 512 bits, the SDM
says about `VPSHUFB`:
> "jmask := (KL-1) & ~0xF
> ...
> index := (index & 0xF) + (j & jmask); // 16-element in-lane lookup
> Dest.byte[ j ] := src.byte[ index ];" -/
noncomputable def x86ShuffleByte (a b : List Val) (i : Nat) : Nat :=
  let index := x86Byte b i
  if Nat.ble 128 index then 0
  else x86Byte a (16 * Nat.div i 16 + Nat.mod index 16)

/-- The SDM, `GF2P8AFFINEQB`:
> "define parity(x):
> t := 0 // single bit
> FOR i := 0 to 7:
> t = t xor x.bit[i]
> return t" -/
noncomputable def x86Parity (x : Nat) : Nat :=
  (List.range 8).foldl (fun t i => Nat.xor t (x86Bit x i)) 0

/-- The SDM, `GF2P8AFFINEQB`, where `row r` is `tsrc2qw.byte[r]`:
> "define affine_byte(tsrc2qw, src1byte, imm):
> FOR i := 0 to 7:
> * parity(x) = 1 if x has an odd number of 1s in it, and 0 otherwise.*
> retbyte.bit[i] := parity(tsrc2qw.byte[7-i] AND src1byte) XOR imm8.bit[i]
> return retbyte" -/
noncomputable def x86AffineByte (row : Nat → Nat) (src1byte imm : Nat) : Nat :=
  (List.range 8).foldl (fun n i =>
    n + Nat.pow 2 i *
      Nat.xor (x86Parity (Nat.land (row (7 - i)) src1byte)) (x86Bit imm i)) 0

/-- Where `p.wrapping_offset(i)` points, if `p` is a pointer to `i8`. -/
noncomputable def x86ElementPlace (p : PtrVal) (i : Nat) : Option MemPlace :=
  match p.allocId with
  | none => none
  | some aid => some ⟨aid, (ptrWrappingAdd 1 p i).offsetBytes.toNat⟩

/-- The first `n` bytes of a masked load. Byte `i` is the `i8` at
`p.wrapping_offset(i)` if bit `i` of the mask `k` is set. Otherwise it is 0 and
memory is not accessed. `avx512bw.rs:6083-6084,6098`:
> "let mask = simd_select_bitmask(k, i8x64::splat(!0), i8x64::ZERO);
> simd_masked_load!(SimdAlign::Unaligned, mask, mem_addr, src.as_i8x64())"
> "_mm512_mask_loadu_epi8(_mm512_setzero_si512(), k, mem_addr)"

`library/core/src/intrinsics/simd/mod.rs:427-431`:
> "For each element, if the corresponding value in `mask` is `!0`, read the
> corresponding pointer offset from `ptr`.
> The first element is loaded from `ptr`, the second from
> `ptr.wrapping_offset(1)` and so on.
> Otherwise if the corresponding value in `mask` is `0`, return the
> corresponding value from `val`."

As for `.ptrReadUnaligned`, a byte without an allocation or an initialized value
is undefined behavior, and one that belongs to a pointer is `.unsupported`. -/
noncomputable def x86MaskedLoad (m : MemoryState) (k : Nat) (p : PtrVal) :
    Nat → Except FaultKind (List Nat)
  | 0 => .ok []
  | i + 1 =>
    match x86MaskedLoad m k p i with
    | .error e => .error e
    | .ok bytes =>
      if Nat.beq (x86Bit k i) 0 then .ok (bytes ++ [0])
      else
        match x86ElementPlace p i with
        | none => .error .undefined
        | some place =>
          match readBytes m place 1 0 with
          | .ok [.init byte none] => .ok (bytes ++ [byte.toNat])
          | .ok [.uninit] => .error .undefined
          | .ok _ => .error .unsupported
          | .error e => .error e

/-- The first `n` elements of a masked store. If bit `i` of the mask `k` is set,
byte `i` of the vector `a` is written to `p.wrapping_offset(i)`.
`avx512bw.rs:6257-6258`:
> "let mask = simd_select_bitmask(mask, i8x64::splat(!0), i8x64::ZERO);
> simd_masked_store!(SimdAlign::Unaligned, mask, mem_addr, a.as_i8x64());"

`library/core/src/intrinsics/simd/mod.rs:450-453`:
> "For each element, if the corresponding value in `mask` is `!0`, write the
> corresponding value in `val` to the pointer offset from `ptr`.
> The first element is written to `ptr`, the second to `ptr.wrapping_offset(1)`
> and so on.
> Otherwise if the corresponding value in `mask` is `0`, do nothing." -/
noncomputable def x86MaskedStore (m : MemoryState) (k : Nat) (p : PtrVal)
    (a : List Val) : Nat → Except FaultKind MemoryState
  | 0 => .ok m
  | i + 1 =>
    match x86MaskedStore m k p a i with
    | .error e => .error e
    | .ok m =>
      if Nat.beq (x86Bit k i) 0 then .ok m
      else
        match x86ElementPlace p i with
        | none => .error .undefined
        | some place =>
          writeBytes m place 0 [.init (UInt8.ofNat (x86Byte a i)) none]

/-- Execute `op`. Reject any mismatch in input and result types, lane validity,
arity, or immediate range. Capture checks that the caller has the CPU features
of the intrinsic.

* `sse2.rs:1215`, `avx.rs:2780`, and `avx512f.rs:31208` replicate the byte:
  > "i8x16::splat(a).as_m128i()"
  > "i8x32::splat(a).as_m256i()"
  > "unsafe { transmute(i8x64::splat(a)) }"
* `ssse3.rs:98`, `avx2.rs:2596`, and `avx512bw.rs:10310` execute the instruction
  `PSHUFB` or `VPSHUFB`, see `x86ShuffleByte`.
* `avx2.rs:278-282`, `_mm256_andnot_si256`:
  > "let all_ones = _mm256_set1_epi8(-1);
  > transmute(simd_and(
  >     simd_xor(a.as_i64x4(), all_ones.as_i64x4()),
  >     b.as_i64x4(),
  > ))"
* `avx2.rs:699`, `_mm256_cmpeq_epi8`:
  > "unsafe { transmute::<i8x32, _>(simd_eq(a.as_i8x32(), b.as_i8x32())) }"

  `library/core/src/intrinsics/simd/mod.rs:285`:
  > "Returns `0` for false and `!0` for true."
* `avx512f.rs:28480-28481`, `_mm512_broadcast_i32x4`:
  > "let a = a.as_i32x4();
  > let ret: i32x16 =
  >     simd_shuffle!(a, a, [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]);"
* `avx512bw.rs:9719-9720`, `_mm512_maskz_mov_epi8`:
  > "let mov = a.as_i8x64();
  > transmute(simd_select_bitmask(k, mov, i8x64::ZERO))"
* `gfni.rs:247`, `_mm512_gf2p8affine_epi64_epi8`:
  > "let r = vgf2p8affineqb_512(x, a, b);"

  The SDM, `VGF2P8AFFINEQB dest, src1, src2, imm8`:
  > "tsrc2 := SRC2.qword[j]
  > ...
  > DEST.qword[j].byte[b] := affine_byte(tsrc2, SRC1.qword[j].byte[b], imm8)"
* `bmi1.rs:39`, `_bextr2_u32`:
  > "unsafe { x86_bmi_bextr_32(a, control) }"

  The SDM, `BEXTR`:
  > "START := SRC2[7:0];
  > LEN := SRC2[15:8];
  > TEMP := ZERO_EXTEND_TO_512 (SRC1 );
  > DEST := ZERO_EXTEND(TEMP[START+LEN -1: START]);" -/
noncomputable def execX86OpV2 (m : MemoryState) (op : X86Op)
    (args : List (MirTy × Val)) (dstTy : MirTy) :
    Except FaultKind (Val × MemoryState) :=
  if !x86OpAdmitted op args dstTy then .error .unsupported
  else
    match op, args.map Prod.snd with
    | .set1Epi8 v, [.scalar a] =>
      .ok (x86OfBytes v (fun _ => a.bits.toNat), m)
    | .shuffleEpi8 v, [.array a, .array b] =>
      .ok (x86OfBytes v (x86ShuffleByte a b), m)
    | .mm256AndnotSi256, [.array a, .array b] =>
      .ok (x86OfBytes .m256i (fun i =>
        Nat.land (Nat.xor (x86Byte a i) 255) (x86Byte b i)), m)
    | .mm256CmpeqEpi8, [.array a, .array b] =>
      .ok (x86OfBytes .m256i (fun i =>
        if Nat.beq (x86Byte a i) (x86Byte b i) then 255 else 0), m)
    | .mm512BroadcastI32x4, [.array a] =>
      .ok (x86OfBytes .m512i (fun i => x86Byte a (Nat.mod i 16)), m)
    | .mm512MaskzMovEpi8, [.scalar k, .array a] =>
      .ok (x86OfBytes .m512i (fun i =>
        if Nat.beq (x86Bit k.bits.toNat i) 0 then 0 else x86Byte a i), m)
    | .mm512Gf2p8affineEpi64Epi8 imm, [.array x, .array a] =>
      .ok (x86OfBytes .m512i (fun i =>
        x86AffineByte (fun r => x86Byte a (8 * Nat.div i 8 + r))
          (x86Byte x i) imm), m)
    | .mm512MaskzLoaduEpi8, [.scalar k, .ptr p] =>
      match x86MaskedLoad m k.bits.toNat p 64 with
      | .ok bytes =>
        .ok (x86OfBytes .m512i (fun i =>
          match getElem? bytes i with
          | some byte => byte
          | none => 0), m)
      | .error e => .error e
    | .mm512MaskStoreuEpi8, [.ptr p, .scalar k, .array a] =>
      match x86MaskedStore m k.bits.toNat p a 64 with
      | .ok m => .ok (.unit, m)
      | .error e => .error e
    | .bextr2U32, [.scalar a, .scalar control] =>
      let start := Nat.mod control.bits.toNat 256
      let len := Nat.mod (Nat.shiftRight control.bits.toNat 8) 256
      .ok (.scalar ⟨.i32, false, BitVec.ofNat 128
        (Nat.mod (Nat.shiftRight a.bits.toNat start) (Nat.pow 2 len))⟩, m)
    | _, _ => .error .unsupported

end Trusted.MirSemantics

end
