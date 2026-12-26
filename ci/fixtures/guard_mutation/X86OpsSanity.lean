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

/-!
# Positive x86 Intrinsic Sanity Check for Guard-Mutation CI

Calls that succeed on every single-guard mutant of
`Trusted/MirSemantics/X86Ops.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

-- The data layout on which these guards are checked.
attribute [instance] lp64Layout

abbrev x86Xmm : MirTy := .simd (.int .i64 true) 2 4

abbrev x86Ymm : MirTy := .simd (.int .i64 true) 4 5

abbrev x86Zmm : MirTy := .simd (.int .i64 true) 8 6

/-- A vector with these lanes. -/
def x86Lanes (lanes : List (BitVec 128)) : Val :=
  .array (lanes.map (fun n => .scalar ⟨.i64, true, n⟩))

def x86Ones : Val := x86Lanes [1, 1, 1, 1, 1, 1, 1, 1]

def x86Mask (k : BitVec 128) : MirTy × Val :=
  (.int .i64 false, .scalar ⟨.i64, false, k⟩)

def x86BytePtr (mu : Mutability) (id : Option AllocId) : MirTy × Val :=
  (.rawPtr mu (.int .i8 true), .ptr ⟨id, 0, .isize⟩)

/-- Allocation 1 has the byte 7, an uninitialized one, and one of a pointer. -/
def x86Mem : MemoryState where
  nextAllocId := 2
  allocations := [⟨1, 0, .mut, [.init 7, .uninit, .init 0 (some 1)], true⟩]

noncomputable def x86Ok (r : Except FaultKind (Val × MemoryState)) : Bool :=
  match r with
  | .ok _ => true
  | .error _ => false

theorem positive_sanity_x86_ops :
    x86Ok (execX86OpV2 x86Mem (.shuffleEpi8 .m512i)
      [(x86Zmm, x86Ones), (x86Zmm, x86Ones)] x86Zmm) = true ∧
    x86Ok (execX86OpV2 x86Mem (.mm512Gf2p8affineEpi64Epi8 255)
      [(x86Zmm, x86Ones), (x86Zmm, x86Ones)] x86Zmm) = true ∧
    x86Ok (execX86OpV2 x86Mem .mm512MaskzLoaduEpi8
      [x86Mask 1, x86BytePtr .shared (some 1)] x86Zmm) = true ∧
    x86Ok (execX86OpV2 x86Mem .mm512MaskStoreuEpi8
      [x86BytePtr .mut (some 1), x86Mask 1, (x86Zmm, x86Ones)] .unit) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

end GuardMutation
