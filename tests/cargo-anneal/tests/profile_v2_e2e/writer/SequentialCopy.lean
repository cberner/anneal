-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Captured
import Trusted.MirSemantics.Boundary
import RedbKernel

namespace SequentialCopy
open Trusted.MirAst Trusted.MirSemantics Captured

private def ptr (i : Nat) : PtrVal := ⟨some i, 0, .isize⟩

private noncomputable def encode (ty : MirTy) (v : Val) :=
  match encodeValV2 profileV2TargetEndian ty v with
  | .ok bs => bs
  | .error _ => []

-- Two variable-length keys (1, 2) followed by two values (2, 1).
private def page : List UInt8 :=
  [1, 0, 2, 0, 21, 0, 0, 0, 23, 0, 0, 0, 25, 0, 0, 0, 26, 0, 0, 0,
    1, 2, 3, 10, 11, 12]

private noncomputable def input (full : Bool) (source : Nat := 3) : Query :=
  let owner := encode ty_3 (.tuple [
    .vec (ptr 2) 1 (if full then 1 else 0), .optionVal none, .optionVal none,
    usizeScalarVal (if full then 2 else 0), usizeScalarVal (if full then 1 else 0),
    .tuple [], .tuple []])
  let item := if full then encode ty_0 (.tuple [
    .slicePtr ⟨some 3, 21, .isize⟩ 2, .slicePtr ⟨some 3, 25, .isize⟩ 1])
    else if source == 2 then
      page.map (fun x => .init x none) ++ List.replicate 6 .uninit
    else List.replicate 32 .uninit
  let view := encode ty_4 (.tuple [.slicePtr (ptr source) 26, .optionVal none,
    .optionVal none, usizeScalarVal 2])
  let positions := encode (.int .isize false) (usizeScalarVal 0)
  { args := [.ptr (ptr 1), .ptr (ptr 4), .slicePtr (ptr 5) 1]
    callerMem := ⟨[⟨1, 3, .mut, owner, true⟩, ⟨2, 3, .mut, item, true⟩,
      ⟨3, 0, .shared, page.map (fun x => .init x none), true⟩,
      ⟨4, 3, .shared, view, true⟩, ⟨5, 3, .shared, positions, true⟩]⟩ }

private noncomputable def run (p : Program) :
    Nat → State → StepResult State TerminalOut
  | 0, s => .step s
  | i + 1, s =>
    match evalStepV2 p s with
    | .step t => run p i t
    | result => result

private noncomputable def call (index : Nat) (q : Query) :=
  let p := entryProgForBody program index
  match initStateV2 p q with
  | .ok s => run p 2200 s
  | .error k => StepResult.fault k

private noncomputable def single : Query :=
  { input false with args := [.ptr (ptr 1), .ptr (ptr 4),
      .optionVal (some (usizeScalarVal 0))] }

private noncomputable def deletion (many full : Bool) : Query :=
  let q := input full
  let selected := encode ty_10 (if many then
      .adtVal 1 (.tuple [.vec (ptr 5) 1 1])
    else .adtVal 0 (.tuple [usizeScalarVal 0]))
  { args := [.ptr (ptr 1), .ptr (ptr 4), .ptr (ptr 6)]
    callerMem := ⟨⟨6, 3, .shared, selected, true⟩ :: q.callerMem.allocations⟩ }

theorem admitted : program.bodies.all (BodyStaticAdmittedV2 program) = true :=
  by decide +kernel

example : ValidEntryArgsV2 body_1 (input false) := by
  unfold ValidEntryArgsV2
  decide +kernel

-- A page cannot overlap the space reserved for the appended pair.
example : ¬ValidEntryArgsV2 body_1 (input false 2) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : ValidEntryArgsV2 body_2 (deletion false false) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : ValidEntryArgsV2 body_3 (deletion true false) := by
  unfold ValidEntryArgsV2
  decide +kernel

-- Skipping the first pair must preserve the provenance and offsets
-- of both slices in the second pair and update both byte counters.
example : call 1 (input false) = .done (.returned ⟨.unit, (input true).callerMem⟩) :=
  by redb_kernel_refl

example : call 0 single = .done (.returned ⟨.unit, (input true).callerMem⟩) :=
  by redb_kernel_refl

example : call 2 (deletion false false) =
    .done (.returned ⟨.unit, (deletion false true).callerMem⟩) :=
  by redb_kernel_refl

example : call 3 (deletion true false) =
    .done (.returned ⟨.unit, (deletion true true).callerMem⟩) :=
  by redb_kernel_refl

end SequentialCopy
