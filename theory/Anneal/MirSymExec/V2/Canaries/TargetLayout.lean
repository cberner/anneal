-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Anneal.MirSymExec.V2.Canaries.ByteOrder
public import Anneal.MirSymExec.V2.Canaries.X86
public import Trusted.Concurrency

/-!
# Canaries for the data layout of the target

`identityProgram` is compiled for `armv7`, whose pointers have 32 bits. Every
claim about it at the default layout, which is the 64-bit one, is refused, and
so is a program whose fields name two different layouts.
-/

@[expose] public section

namespace Anneal.MirSymExec.V2.Canaries.TargetLayout
open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2.Canaries.X86

/-- The identity function without an x86 feature. -/
def body : Body := { identityBody with targetFeature := .baseline }

/-- A program for `target` with pointers of `bits` bits. -/
def program (target : CaptureTarget) (bits : Nat) : Program :=
  { identityProgram with
    bodies := [body]
    pointerWidthBits := bits
    target := target }

/-- The layout of the target admits the program of each target. -/
theorem own_layout_admitted :
    @BodyStaticAdmittedV2 littleEndian arm32Layout
        (program .armv7UnknownLinuxGnueabihf 32) body = true ∧
      BodyStaticAdmittedV2 (program .x86_64UnknownLinuxGnu 64) body = true :=
  ⟨rfl, rfl⟩

/-- The default layout admits no `armv7` program, whichever width it states. A
layout with the right width and another alignment does not either. -/
theorem other_layout_refused :
    BodyStaticAdmittedV2 (program .armv7UnknownLinuxGnueabihf 32) body = false ∧
      BodyStaticAdmittedV2 (program .armv7UnknownLinuxGnueabihf 64) body =
        false ∧
      @BodyStaticAdmittedV2 littleEndian
        { arm32Layout with aligns := lp64Layout.aligns }
        (program .armv7UnknownLinuxGnueabihf 32) body = false ∧
      @BodyStaticAdmittedV2 littleEndian arm32Layout
        (program .x86_64UnknownLinuxGnu 32) body = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- At the default layout no `armv7` program is verified, for any
specification. This is what a proof would show that names no layout and does
not import the captured module. -/
theorem default_layout_verifies_nothing (bits : Nat) (specs : SpecsV2) :
    ¬ ProgramVerifiedV2 (program .armv7UnknownLinuxGnueabihf bits) specs := by
  intro h
  have e : bits = 64 := Nat.eq_of_beq_eq_true h.1
  subst e
  exact Bool.noConfusion (h.2.2.2.2.2.1 0 body rfl).2.1

/-- The crate claim runs a program with the layout of its target, so no claim
holds for a program that states another pointer width. -/
theorem crate_claim_needs_width_of_target (specs : SpecsV2) :
    ¬ CrateTheoremV2
        { program := program .armv7UnknownLinuxGnueabihf 64, specs } ∧
      ¬ CrateTheoremV2
        { program := program .x86_64UnknownLinuxGnu 32, specs } ∧
      ¬ UnitTheoremV2
        { program := { program .armv7UnknownLinuxGnueabihf 64 with
            scope := .unit }, specs } :=
  ⟨fun h => Bool.noConfusion h.2.1, fun h => Bool.noConfusion h.2.1,
    fun h => Bool.noConfusion h.2.1⟩

/-- The profiles that model 64-bit targets only refuse the program: Profile v1,
Tree Borrows, and the concurrent machine. -/
theorem narrow_program_refused_by_other_profiles :
    BodyStaticAdmitted { program .armv7UnknownLinuxGnueabihf 32 with
        mirProfileVersion := 1 } body = false ∧
      BodyStaticAdmittedTb { program .armv7UnknownLinuxGnueabihf 32 with
        mirProfileVersion := 3 } body = false ∧
      Trusted.Concurrency.concurrentTargetAdmittedV2
        .armv7UnknownLinuxGnueabihf = false :=
  ⟨rfl, rfl, rfl⟩

/-- `usize` and pointers have the size and the alignment that the layout says,
and `u64` keeps its own. -/
theorem sizes_follow_layout :
    @layoutOfTyV2 arm32Layout (.int .isize false) = some ⟨4, 2⟩ ∧
      @layoutOfTyV2 arm32Layout (.ref .shared (.slice (.int .i8 false))) =
        some ⟨8, 2⟩ ∧
      @layoutOfTyV2 arm32Layout (.int .i64 false) = some ⟨8, 3⟩ ∧
      @layoutOfTyV2 arm32Layout (.int .i128 false) = some ⟨16, 3⟩ ∧
      layoutOfTyV2 (.int .isize false) = some ⟨8, 3⟩ ∧
      layoutOfTyV2 (.ref .shared (.slice (.int .i8 false))) = some ⟨16, 3⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

open Anneal.MirSymExec.V2.Canaries.ByteOrder (LoopRuns) in
/-- A loop over `chunks_exact(2).enumerate()` runs with a cursor of 32-bit
words, whatever their byte order, and with one of 16-bit words. -/
theorem chunk_loop_follows_layout :
    @LoopRuns littleEndian arm32Layout 4 ∧
      @LoopRuns bigEndian arm32Layout 4 ∧
      @LoopRuns littleEndian msp430Layout 2 :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-- The item of that loop in an `Option` has no layout on any target, so no
pointer can reach its bytes. -/
theorem numbered_chunk_has_no_layout (tp : TargetLayoutProfile) :
    @layoutOfTyV2 tp (.option (.tuple
      [.int .isize false, .ref .shared (.slice (.int .i8 false))])) = none :=
  rfl

/-- An allocation of 64 bytes. -/
def bytes64 : MemoryState where
  nextAllocId := 2
  allocations :=
    [⟨1, 3, .shared, List.replicate 64 (.init 0 none), true⟩]

/-- `as_chunks::<n>` on the first `len` elements of type `elem` in it. -/
noncomputable def asChunks [TargetLayoutProfile] (elem : MirTy) (len : UInt64)
    (n : Nat) : CoreCallOutcome :=
  execCoreContractOpOutcome bytes64 (.sliceAsChunks elem n)
    [(.ref .shared (.slice elem), .slicePtr ⟨some 1, 0, .isize⟩ len)]
    (.tuple [.ref .shared (.slice (.array elem n)), .ref .shared (.slice elem)])

/-- The result with `chunks` chunks and `rest` elements from byte `start` on. -/
def splitAt (chunks start rest : UInt64) : CoreCallOutcome :=
  .ok (.tuple [.slicePtr ⟨some 1, 0, .isize⟩ chunks,
    .slicePtr ⟨some 1, start, .isize⟩ rest]) bytes64

/-- `as_chunks` moves by the size that the layout gives an array of `usize`. -/
theorem as_chunks_stride_follows_layout :
    let pair := MirTy.array (.int .isize false) 2
    @asChunks arm32Layout pair 3 2 = splitAt 1 16 1 ∧
      @asChunks msp430Layout pair 3 2 = splitAt 1 8 1 ∧
      asChunks pair 3 2 = splitAt 1 32 1 :=
  ⟨rfl, rfl, rfl⟩

/-- A chunk has at most `isize::MAX` bytes. With 32-bit pointers, a chunk of
`2^25` arrays of 64 bytes is too large, and with 16-bit pointers one of 512. -/
theorem as_chunks_bound_follows_layout :
    let stripe := MirTy.array (.int .i8 false) 64
    @asChunks arm32Layout stripe 1 33554431 = splitAt 0 0 1 ∧
      @asChunks arm32Layout stripe 1 33554432 = .fault .unsupported ∧
      @asChunks msp430Layout stripe 1 511 = splitAt 0 0 1 ∧
      @asChunks msp430Layout stripe 1 512 = .fault .unsupported ∧
      asChunks stripe 1 33554432 = splitAt 0 0 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A body that takes a byte slice. -/
def sliceBody : Body :=
  { body with locals := [.unit, .ref .shared (.slice (.int .i8 false))] }

/-- An empty slice without provenance at address `a`. -/
def emptyAt (a : UInt64) : Query :=
  ⟨[.slicePtr ⟨none, a, .isize⟩ 0], ⟨[]⟩⟩

/-- No 32-bit pointer holds the address `2^32`, so a query with a slice there
is no input of the program. The last address that fits is one. -/
theorem entry_address_fits :
    ¬ @ValidEntryArgsV2 littleEndian arm32Layout sliceBody
        (emptyAt 4294967296) ∧
      @ValidEntryArgsV2 littleEndian arm32Layout sliceBody
        (emptyAt 4294967295) ∧
      ValidEntryArgsV2 sliceBody (emptyAt 4294967296) :=
  ⟨fun h => Bool.noConfusion h.2.2.2.2.1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Pointer arithmetic wraps at the pointer width. -/
theorem pointer_arithmetic_wraps :
    (@ptrWrappingAdd arm32Layout 1 ⟨some 1, 4294967295, .isize⟩ 1).offsetBytes =
        0 ∧
      (@ptrWrappingSub arm32Layout 1 ⟨some 1, 0, .isize⟩ 1).offsetBytes =
        4294967295 ∧
      (ptrWrappingAdd 1 ⟨some 1, 4294967295, .isize⟩ 1).offsetBytes =
        4294967296 :=
  ⟨rfl, rfl, rfl⟩

/-- `thumbv6m` has the layout of `armv7`, and only that layout admits its
programs. -/
theorem thumbv6m_layout :
    @BodyStaticAdmittedV2 littleEndian arm32Layout (program .thumbv6mNoneEabi 32) body =
        true ∧
      BodyStaticAdmittedV2 (program .thumbv6mNoneEabi 32) body = false :=
  ⟨rfl, rfl⟩

/-- `wasm32` aligns `u128` to 16 bytes, so the layout of `armv7` does not admit
its programs. -/
theorem wasm32_layout :
    @BodyStaticAdmittedV2 littleEndian ilp32Layout (program .wasm32UnknownUnknown 32) body =
        true ∧
      @BodyStaticAdmittedV2 littleEndian arm32Layout (program .wasm32UnknownUnknown 32)
        body = false ∧
      @layoutOfTyV2 ilp32Layout (.int .i128 false) = some ⟨16, 4⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- With 16-bit pointers `usize` has two bytes, no integer is aligned to more
than two bytes, and the last address is `65535`. -/
theorem msp430_layout :
    @BodyStaticAdmittedV2 littleEndian msp430Layout (program .msp430NoneElf 16) body =
        true ∧
      @BodyStaticAdmittedV2 littleEndian msp430Layout (program .msp430NoneElf 32) body =
        false ∧
      @layoutOfTyV2 msp430Layout (.int .isize false) = some ⟨2, 1⟩ ∧
      @layoutOfTyV2 msp430Layout (.int .i64 false) = some ⟨8, 1⟩ ∧
      @layoutOfTyV2 msp430Layout (.ref .shared (.slice (.int .i8 false))) =
        some ⟨4, 1⟩ ∧
      ¬ @ValidEntryArgsV2 littleEndian msp430Layout sliceBody (emptyAt 65536) ∧
      @ValidEntryArgsV2 littleEndian msp430Layout sliceBody (emptyAt 65535) ∧
      (@ptrWrappingAdd msp430Layout 1 ⟨some 1, 65535, .isize⟩ 1).offsetBytes =
        0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun h => Bool.noConfusion h.2.2.2.2.1,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

end Anneal.MirSymExec.V2.Canaries.TargetLayout

end
