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
import Trusted.MirSemantics.X86Dispatch

/-!
# Positive x86 Dispatch Sanity Check for Guard-Mutation CI

Bodies that ask CPU feature detectors before a call, and a check that the
ordinary dispatcher keeps its call on every single-guard mutant of
`Trusted/MirSemantics/X86Dispatch.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Ask the detector for `f`, write its answer to `dst`, and go to `next`. -/
def x86Ask (f : X86Feature) (next : Nat) (dst : Place := ⟨2, []⟩)
    (u : UnwindAction := .continue_) : BasicBlock where
  statements := []
  terminator := .coreCall (.x86Detect f false) [] dst (some next) u

/-- Go to `yes` if local 2 holds `true` after `stmts`, else to `no`. -/
def x86Test (no yes : Nat) (stmts : List StatementKind := []) :
    BasicBlock where
  statements := stmts
  terminator := .switchInt (.move ⟨2, []⟩) ⟨[(0, no)], yes⟩

def x86Goto (next : Nat) (stmts : List StatementKind := []) : BasicBlock where
  statements := stmts
  terminator := .goto next

/-- Call body 0, which is not looked at here, and write the result to `dst`. -/
def x86Enter (next : Nat) (dst : LocalId := 0) : BasicBlock where
  statements := []
  terminator := .call 0 [] ⟨dst, []⟩ (some next) .continue_

def x86Leave : BasicBlock where
  statements := []
  terminator := .return_

def x86Set (bits : BitVec 128) : StatementKind :=
  .assign ⟨2, []⟩ (.use (.constant ⟨.bool, .scalar bits⟩))

def x86Blocks (blocks : List BasicBlock) : Body where
  argumentCount := 0
  locals := [.unit, .bool, .bool]
  basicBlocks := blocks

/-- `if detector(f) { fast() }`, with the call in block 2. -/
def x86Guard (f : X86Feature) : Body :=
  x86Blocks [x86Ask f 1, x86Test 3 2, x86Enter 3, x86Leave]

def x86Leaf : Body := x86Blocks [x86Leave]

/-- The targets whose CPUs have only what the x86-64 architecture includes. -/
def x86LinuxTargets : List CaptureTarget :=
  [.x86_64UnknownLinuxGnu, .x86_64UnknownLinuxMusl, .i686UnknownLinuxGnu,
    .x86_64UnknownLinuxGnux32]

theorem positive_sanity_x86_dispatch :
    x86CallCovered [] [.avx2] (x86Guard .avx2) 2 = true ∧
    x86CallCovered [] [.avx512bw] (x86Guard .avx512bw) 2 = true ∧
    x86CallCovered [.avx512f] [.avx2] (x86Guard .ssse3) 2 = true ∧
    coversX86 [.avx512f] [.avx2] = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A program for `target` without bodies. -/
noncomputable def x86Prog (target : CaptureTarget)
    (build : X86Requirement := []) : Program where
  scope := .crate
  bodies := []
  pointerWidthBits := target.layoutProfile.ptrBits
  mirProfileVersion := 2
  targetFeature := build
  target := target

/-- What a body that requires `own` can call on `target`. -/
noncomputable def x86Can (target : CaptureTarget) (required : X86Requirement)
    (build own : X86Requirement := []) : Bool :=
  coversX86 (x86Available (x86Prog target build)
    { x86Leaf with targetFeature := own }) required

theorem positive_sanity_x86_baseline :
    x86LinuxTargets.all (fun t => x86Can t [.fxsr, .sse, .sse2, .x87]) = true ∧
    x86Can .x86_64PcWindowsMsvc [.cmpxchg16b, .fxsr, .lahfsahf, .sse3, .x87] =
      true ∧
    x86Can .x86_64AppleDarwin
      [.cmpxchg16b, .fxsr, .lahfsahf, .sse3, .ssse3, .sse4_1, .x87] = true ∧
    x86Can .x86_64UnknownLinuxGnu [.avx2] [.avx512f] [] = true ∧
    x86Can .x86_64UnknownLinuxGnu [.avx2] [] [.avx512f] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end GuardMutation
