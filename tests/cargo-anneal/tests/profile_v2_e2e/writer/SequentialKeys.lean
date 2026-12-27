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

namespace SequentialKeys
open Trusted.MirAst Trusted.MirSemantics

private noncomputable def run (p : Program) :
    Nat → State → StepResult State TerminalOut
  | 0, s => .step s
  | i + 1, s =>
    match evalStepV2 p s with
    | .step t => run p i t
    | result => result

private noncomputable def call (p : Program) (q : Query) (n : Nat) :
    StepResult State TerminalOut :=
  match initStateV2 p q with
  | .ok s => run p n s
  | .error k => .fault k

private noncomputable def width (w : Option Nat) :=
  Val.optionVal (w.map usizeScalarVal)

open Captured

private def ptr (id : Nat) : PtrVal := ⟨some id, 0, .isize⟩

private noncomputable def encode (ty : MirTy) (v : Val) :=
  match encodeValV2 profileV2TargetEndian ty v with
  | .ok bs => bs
  | .error _ => []

private def addition : Val := .slicePtr ⟨some 5, 1, .isize⟩ 3

-- The prefix contains both a borrowed and an owned key. The new
-- borrowed key overlaps the first key in a read-only allocation.
private noncomputable def input (write full : Bool) (id : Nat)
    (total : Nat) : Query :=
  let parent := encode (if write then ty_10 else ty_7) (.tuple [
    .vec (danglingAligned 4) 0 0, .vec (ptr 4) 3 (if full then 3 else 2),
    usizeScalarVal total, width none, .tuple [], .tuple []])
  let first := encode ty_2 (.adtVal 0 (.tuple [.slicePtr (ptr id) 2]))
  let second := encode ty_2 (.adtVal 1 (.tuple [.vec (ptr 6) 3 3]))
  let last := if full then encode ty_2 (.adtVal 0 (.tuple [addition]))
    else List.replicate 24 .uninit
  let values := [1, 2, 3, 4].map fun b => AllocByte.init b none
  { args := .ptr (ptr 1) :: if write then [addition] else []
    callerMem := ⟨[⟨1, 3, .mut, parent, true⟩,
      ⟨4, 3, .mut, first ++ second ++ last, true⟩,
      ⟨5, 0, .shared, values, true⟩, ⟨6, 0, .mut, values.take 3, true⟩]⟩ }

private noncomputable def sizes := input false false 5 5
private noncomputable def writer := input true false 5 5
private noncomputable def push := entryProgForBody program 1

theorem admitted : program.bodies.all (BodyStaticAdmittedV2 program) = true :=
  by decide +kernel

example : ValidEntryArgsV2 body_0 sizes := by
  unfold ValidEntryArgsV2
  decide +kernel

example : ValidEntryArgsV2 body_1 writer := by
  unfold ValidEntryArgsV2
  decide +kernel

example : call program sizes 220 =
    .done (.returned ⟨usizeScalarVal 93, sizes.callerMem⟩) :=
  by redb_kernel_refl

example : call push writer 220 =
    .done (.returned ⟨.unit, (input true true 5 8).callerMem⟩) :=
  by redb_kernel_refl

example : ¬ValidEntryArgsV2 body_1 (input true false 99 5) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : ¬ValidEntryArgsV2 body_1 (input true false 6 5) := by
  unfold ValidEntryArgsV2
  decide +kernel

end SequentialKeys
