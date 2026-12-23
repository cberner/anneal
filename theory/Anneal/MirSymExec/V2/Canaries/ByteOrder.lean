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

/-- The concurrent machine is little-endian and admits no big-endian target. -/
theorem no_concurrent_big_endian_target :
    Trusted.Concurrency.concurrentTargetAdmittedV2 .aarch64BeUnknownLinuxGnu =
      false :=
  rfl

end Anneal.MirSymExec.V2.Canaries.ByteOrder

end
