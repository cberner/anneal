-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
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
