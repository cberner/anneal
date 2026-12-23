-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.X86Ops
import X86OpsSanity

/-!
# Leaf Guard Refutations for `Trusted.MirSemantics.X86Ops`

Each theorem states that one call of an x86 intrinsic is refused, or what it
returns. The fixture does not depend on `Boundary.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Guard `x86_ops_argument_types`: an array of the lanes is not a vector. -/
theorem refute_x86_ops_argument_types :
    x86Ok (execX86OpV2 x86Mem (.shuffleEpi8 .m512i)
      [(x86Zmm, x86Ones), (.array (.int .i64 true) 8, x86Ones)] x86Zmm) =
      false :=
  rfl

/-- Guard `x86_ops_result_type`: the result of an AVX-512 shuffle is not a
`__m256i`. -/
theorem refute_x86_ops_result_type :
    x86Ok (execX86OpV2 x86Mem (.shuffleEpi8 .m512i)
      [(x86Zmm, x86Ones), (x86Zmm, x86Ones)] (.simd (.int .i64 true) 4 5)) =
      false :=
  rfl

/-- Guard `x86_ops_argument_values`: a vector with two lanes and one with a lane
of more than 64 bits are no `__m512i`. -/
theorem refute_x86_ops_argument_values :
    x86Ok (execX86OpV2 x86Mem (.shuffleEpi8 .m512i)
      [(x86Zmm, x86Ones), (x86Zmm, x86Lanes [1, 1])] x86Zmm) = false ∧
    x86Ok (execX86OpV2 x86Mem (.shuffleEpi8 .m512i)
      [(x86Zmm, x86Ones),
        (x86Zmm, x86Lanes [0x10000000000000000, 1, 1, 1, 1, 1, 1, 1])]
      x86Zmm) = false :=
  ⟨rfl, rfl⟩

/-- Guard `x86_ops_immediate`: the immediate has 8 bits. -/
theorem refute_x86_ops_immediate :
    x86Ok (execX86OpV2 x86Mem (.mm512Gf2p8affineEpi64Epi8 256)
      [(x86Zmm, x86Ones), (x86Zmm, x86Ones)] x86Zmm) = false :=
  rfl

/-- Guard `x86_ops_memory_load`: a masked load accesses memory. -/
theorem refute_x86_ops_memory_load :
    x86OpAccessesMemory .mm512MaskzLoaduEpi8 = true := rfl

/-- Guard `x86_ops_memory_store`: a masked store accesses memory. -/
theorem refute_x86_ops_memory_store :
    x86OpAccessesMemory .mm512MaskStoreuEpi8 = true := rfl

/-- Guard `x86_ops_load_pointer`: no byte can be read without an allocation. -/
theorem refute_x86_ops_load_pointer :
    x86Ok (execX86OpV2 x86Mem .mm512MaskzLoaduEpi8
      [x86Mask 1, x86BytePtr .shared none] x86Zmm) = false :=
  rfl

/-- Guard `x86_ops_load_uninit`: a selected byte must be initialized. -/
theorem refute_x86_ops_load_uninit :
    x86Ok (execX86OpV2 x86Mem .mm512MaskzLoaduEpi8
      [x86Mask 2, x86BytePtr .shared (some 1)] x86Zmm) = false :=
  rfl

/-- Guard `x86_ops_load_provenance`: a selected byte must not belong to a
pointer. -/
theorem refute_x86_ops_load_provenance :
    x86Ok (execX86OpV2 x86Mem .mm512MaskzLoaduEpi8
      [x86Mask 4, x86BytePtr .shared (some 1)] x86Zmm) = false :=
  rfl

/-- Guard `x86_ops_store_pointer`: no byte can be written without an
allocation. -/
theorem refute_x86_ops_store_pointer :
    x86Ok (execX86OpV2 x86Mem .mm512MaskStoreuEpi8
      [x86BytePtr .mut none, x86Mask 1, (x86Zmm, x86Ones)] .unit) = false :=
  rfl

/-- Guard `x86_ops_element_place`: element 3 is out of bounds. -/
theorem refute_x86_ops_element_place :
    x86Ok (execX86OpV2 x86Mem .mm512MaskStoreuEpi8
      [x86BytePtr .mut (some 1), x86Mask 8, (x86Zmm, x86Ones)] .unit) = false :=
  rfl

/-- Guard `x86_ops_set1`: every byte of the result is the argument. -/
theorem refute_x86_ops_set1 :
    execX86OpV2 x86Mem (.set1Epi8 .m128i)
      [(.int .i8 true, .scalar ⟨.i8, true, 0x5A⟩)] x86Xmm =
      .ok (x86Lanes [0x5A5A5A5A5A5A5A5A, 0x5A5A5A5A5A5A5A5A], x86Mem) :=
  rfl

/-- Guard `x86_ops_shuffle`: the bytes of the second vector select bytes of the
first one. An index with the high bit selects 0. -/
theorem refute_x86_ops_shuffle :
    execX86OpV2 x86Mem (.shuffleEpi8 .m128i)
      [(x86Xmm, x86Lanes [0x1716151413121110, 0x1F1E1D1C1B1A1918]),
        (x86Xmm, x86Lanes [0x08090A0B0C0D0E0F, 0x8001020304050607])] x86Xmm =
      .ok (x86Lanes [0x18191A1B1C1D1E1F, 0x0011121314151617], x86Mem) :=
  rfl

/-- Guard `x86_ops_andnot`: the first vector is complemented, not the second
one. -/
theorem refute_x86_ops_andnot :
    execX86OpV2 x86Mem .mm256AndnotSi256
      [(x86Ymm, x86Lanes [0x00FF00FF0F0F0F0F, 0, 0, 0]),
        (x86Ymm, x86Lanes [0x123456789ABCDEF0, 0, 1, 2])] x86Ymm =
      .ok (x86Lanes [0x1200560090B0D0F0, 0, 1, 2], x86Mem) :=
  rfl

/-- Guard `x86_ops_cmpeq`: a byte of the result has all bits set or none. -/
theorem refute_x86_ops_cmpeq :
    execX86OpV2 x86Mem .mm256CmpeqEpi8
      [(x86Ymm, x86Lanes [0x0102030405060708, 1, 2, 3]),
        (x86Ymm, x86Lanes [0x0102030405060700, 1, 3, 0x0300000000000003])]
      x86Ymm =
      .ok (x86Lanes [0xFFFFFFFFFFFFFF00, 0xFFFFFFFFFFFFFFFF,
        0xFFFFFFFFFFFFFF00, 0x00FFFFFFFFFFFFFF], x86Mem) :=
  rfl

/-- Guard `x86_ops_broadcast`: all four blocks of the result are the
argument. -/
theorem refute_x86_ops_broadcast :
    execX86OpV2 x86Mem .mm512BroadcastI32x4 [(x86Xmm, x86Lanes [1, 2])]
      x86Zmm =
      .ok (x86Lanes [1, 2, 1, 2, 1, 2, 1, 2], x86Mem) :=
  rfl

/-- Guard `x86_ops_maskz_mov`: a byte whose bit in the mask is clear becomes 0.
-/
theorem refute_x86_ops_maskz_mov :
    execX86OpV2 x86Mem .mm512MaskzMovEpi8
      [x86Mask 0x8000000000000005,
        (x86Zmm, x86Lanes [0x1716151413121110, 1, 1, 1, 1, 1, 1,
          0x1716151413121110])] x86Zmm =
      .ok (x86Lanes [0x120010, 0, 0, 0, 0, 0, 0, 0x1700000000000000],
        x86Mem) :=
  rfl

/-- Guards `x86_ops_affine_rows`, `x86_ops_affine_matrix`, and
`x86_ops_affine_constant`: each lane of the second vector is a matrix, here the
identity. Its last byte has the row for bit 0. The immediate is added to every
byte of the product. -/
theorem refute_x86_ops_affine :
    let id := 0x0102040810204080
    execX86OpV2 x86Mem (.mm512Gf2p8affineEpi64Epi8 0x0F)
      [(x86Zmm, x86Lanes [0x1716151413121110, 0, 0, 0, 0, 0, 0, 1]),
        (x86Zmm, x86Lanes [id, id, id, id, id, id, id, id])] x86Zmm =
      .ok (x86Lanes [0x18191A1B1C1D1E1F, 0x0F0F0F0F0F0F0F0F,
        0x0F0F0F0F0F0F0F0F, 0x0F0F0F0F0F0F0F0F, 0x0F0F0F0F0F0F0F0F,
        0x0F0F0F0F0F0F0F0F, 0x0F0F0F0F0F0F0F0F, 0x0F0F0F0F0F0F0F0E], x86Mem) :=
  rfl

/-- Guard `x86_ops_bextr`: the result has only the 8 bits from bit 4 on. -/
theorem refute_x86_ops_bextr :
    execX86OpV2 x86Mem .bextr2U32
      [(.int .i32 false, .scalar ⟨.i32, false, 0x89ABCDEF⟩),
        (.int .i32 false, .scalar ⟨.i32, false, 0x0804⟩)] (.int .i32 false) =
      .ok (.scalar ⟨.i32, false, 0xDE⟩, x86Mem) :=
  rfl

end GuardMutation
