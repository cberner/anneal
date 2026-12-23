-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Anneal.Framework
public import Anneal.MirSymExec.V2.Canaries.X86
public import Trusted.Concurrency

/-!
# Canaries for the byte order of the target

`program .aarch64BeUnknownLinuxGnu` is compiled for a big-endian target. Every
claim about it on the default machine, which is little-endian, is refused.
-/

@[expose] public section

namespace Anneal.MirSymExec.V2.Canaries.ByteOrder
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-- `u32::to_ne_bytes`, which returns the bytes of its argument in memory
order. -/
def body : Body where
  argumentCount := 1
  locals := [.array (.int .i8 false) 4, .int .i32 false]
  basicBlocks := [{
    statements := [.assign ⟨0, []⟩
      (.cast .transmute (.copy ⟨1, []⟩) (.array (.int .i8 false) 4))]
    terminator := .return_ }]
  identity := "rust-path-v1::to_ne_bytes"

def program (target : CaptureTarget) : Program where
  bodies := [body]
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .crate
  hasLocalPanicHandler := false
  target := target

def byte (n : Nat) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩

/-- The query with the argument `0x01020304`. -/
def query : Query := ⟨[.scalar ⟨.i32, false, 0x01020304⟩], ⟨[]⟩⟩

/-- The result of the two steps that the program takes on the machine
`order`. -/
noncomputable def run (order : ByteOrder) (target : CaptureTarget) :
    StepResult State TerminalOut :=
  match initStateV2 (program target) query with
  | .error f => .fault f
  | .ok s =>
    match evalStepV2 (program target) s with
    | .step t => evalStepV2 (program target) t
    | r => r

/-- The same program returns the bytes in the order of the machine. -/
theorem bytes_follow_machine (target : CaptureTarget) :
    run littleEndian target = .done (.returned
        ⟨.array [byte 4, byte 3, byte 2, byte 1], ⟨[]⟩⟩) ∧
      run bigEndian target = .done (.returned
        ⟨.array [byte 1, byte 2, byte 3, byte 4], ⟨[]⟩⟩) :=
  ⟨rfl, rfl⟩

/-- Only the machine with the byte order of its target admits a program. -/
theorem admitted_on_own_machine :
    BodyStaticAdmittedV2 (program .aarch64UnknownLinuxGnu) body = true ∧
      @BodyStaticAdmittedV2 bigEndian lp64Layout
        (program .aarch64BeUnknownLinuxGnu) body = true ∧
      BodyStaticAdmittedV2 (program .aarch64BeUnknownLinuxGnu) body = false ∧
      @BodyStaticAdmittedV2 bigEndian lp64Layout
        (program .aarch64UnknownLinuxGnu) body = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- On the other machine a program is not verified, for any specification. This
is what a proof would show that forgets to declare the machine. -/
theorem other_machine_verifies_nothing (specs : SpecsV2) :
    ¬ ProgramVerifiedV2 (program .aarch64BeUnknownLinuxGnu) specs ∧
      ¬ @ProgramVerifiedV2 bigEndian lp64Layout
        (program .aarch64UnknownLinuxGnu) specs :=
  ⟨fun h => Bool.noConfusion (h.2.2.2.2.2.1 0 body rfl).2.1,
    fun h => Bool.noConfusion (h.2.2.2.2.2.1 0 body rfl).2.1⟩

/-- The crate claim runs a program on the machine of its target, although the
instance in scope here is the little-endian one. -/
theorem crate_claim_runs_on_target (specs : SpecsV2) :
    (CrateTheoremV2 { program := program .aarch64BeUnknownLinuxGnu, specs } ↔
        @ProgramVerifiedV2 bigEndian lp64Layout
          (program .aarch64BeUnknownLinuxGnu) specs) ∧
      (CrateTheoremV2 { program := program .aarch64UnknownLinuxGnu, specs } ↔
        ProgramVerifiedV2 (program .aarch64UnknownLinuxGnu) specs) :=
  ⟨⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩, ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩⟩

/-- So does the envelope claim of `Trusted.Framework`. -/
theorem envelope_claim_runs_on_target (specs : SpecsV2) :
    Trusted.Framework.CrateEnvelopeTheoremV2
        { program := program .aarch64BeUnknownLinuxGnu, specs } ↔
      @ProgramVerifiedV2 bigEndian lp64Layout
        (program .aarch64BeUnknownLinuxGnu) specs :=
  (Anneal.Framework.crateEnvelopeTheoremV2_iff_crateTheoremV2 _).trans
    (crate_claim_runs_on_target specs).1

/-- `s390x` is big-endian and aligns `u128` to 8 bytes. A machine with only one
of these two properties admits no program for it. -/
theorem s390x_admitted_on_own_machine :
    @BodyStaticAdmittedV2 bigEndian s390xLayout (program .s390xUnknownLinuxGnu)
        body = true ∧
      @BodyStaticAdmittedV2 bigEndian lp64Layout (program .s390xUnknownLinuxGnu)
        body = false ∧
      @BodyStaticAdmittedV2 littleEndian s390xLayout
        (program .s390xUnknownLinuxGnu) body = false :=
  ⟨rfl, rfl, rfl⟩

/-- The bytes 0 to 23 in an allocation with alignment 8. -/
def aligned8 : MemoryState where
  nextAllocId := 2
  allocations := [⟨1, 3, .shared,
    (List.range 24).map fun i => .init (.ofNat i) none, true⟩]

/-- On `s390x` a `u128` loads from a multiple of 8, highest byte first. The
layout of `aarch64_be` refuses the same load, because it needs a multiple of
16. -/
theorem u128_loads_at_alignment_8 :
    @loadIndirectV2 bigEndian s390xLayout aligned8 (.int .i128 false) ⟨1, 8⟩ =
        .ok (some (.scalar
          ⟨.i128, false, 0x08090a0b0c0d0e0f1011121314151617⟩)) ∧
      @loadIndirectV2 bigEndian lp64Layout aligned8 (.int .i128 false) ⟨1, 8⟩ =
        .error .undefined :=
  ⟨rfl, rfl⟩

/-- The overflow pair of a `u128` shrinks with its alignment. Pointers and
`u64` are as on the other 64-bit targets. -/
theorem s390x_sizes :
    @layoutOfTyV2 s390xLayout (.tuple [.int .i128 false, .bool]) =
        some ⟨24, 3⟩ ∧
      layoutOfTyV2 (.tuple [.int .i128 false, .bool]) = some ⟨32, 4⟩ ∧
      @layoutOfTyV2 s390xLayout (.ref .shared (.slice (.int .i8 false))) =
        some ⟨16, 3⟩ ∧
      @layoutOfTyV2 s390xLayout (.int .i64 false) = some ⟨8, 3⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `powerpc` is big-endian and has 32-bit pointers. A machine with only one of
these two properties admits no program for it. -/
theorem powerpc_admitted_on_own_machine :
    let powerpc :=
      { program .powerpcUnknownLinuxGnu with pointerWidthBits := 32 }
    @BodyStaticAdmittedV2 bigEndian arm32Layout powerpc body = true ∧
      @BodyStaticAdmittedV2 bigEndian lp64Layout powerpc body = false ∧
      @BodyStaticAdmittedV2 littleEndian arm32Layout powerpc body = false ∧
      @BodyStaticAdmittedV2 bigEndian lp64Layout
        (program .powerpcUnknownLinuxGnu) body = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- There a slice reference is two words of four bytes, highest byte first. -/
theorem powerpc_slice_reference :
    @encodeValV2 arm32Layout .big (.ref .shared (.slice (.int .i8 false)))
        (.slicePtr ⟨some 7, 0x01020304, .isize⟩ 0x05060708) =
      .ok ([.init 1 (some 7), .init 2 (some 7), .init 3 (some 7),
        .init 4 (some 7), .init 5 none, .init 6 none, .init 7 none,
        .init 8 none]) :=
  rfl

/-- The concurrent machine is little-endian and admits no big-endian target. -/
theorem no_concurrent_big_endian_target :
    Trusted.Concurrency.concurrentTargetAdmittedV2 .aarch64BeUnknownLinuxGnu =
        false ∧
      Trusted.Concurrency.concurrentTargetAdmittedV2 .s390xUnknownLinuxGnu =
        false ∧
      Trusted.Concurrency.concurrentTargetAdmittedV2 .powerpcUnknownLinuxGnu =
        false :=
  ⟨rfl, rfl, rfl⟩

end Anneal.MirSymExec.V2.Canaries.ByteOrder

end
