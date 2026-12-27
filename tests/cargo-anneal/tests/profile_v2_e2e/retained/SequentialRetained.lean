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

namespace RetainedSequential
open Trusted.MirAst Trusted.MirSemantics Captured

private def ptr (i : Nat) : PtrVal := ⟨some i, 0, .isize⟩

private noncomputable def encode (t : MirTy) (v : Val) :=
  match encodeValV2 profileV2TargetEndian t v with
  | .ok bs => bs
  | .error _ => []

-- Three variable-size pairs occupy two, six and four payload bytes.
-- The leaf header and both offset tables take 28 bytes.
private def page : List UInt8 :=
  [1, 0, 3, 0, 29, 0, 0, 0, 31, 0, 0, 0, 34, 0, 0, 0,
    35, 0, 0, 0, 39, 0, 0, 0, 40, 0, 0, 0,
    1, 2, 2, 3, 3, 3, 4, 5, 5, 5, 5, 6]

private noncomputable def input (indexes : List Nat) : Query :=
  let view := encode ty_0 (.tuple [.slicePtr (ptr 2) 40, .optionVal none,
    .optionVal none, usizeScalarVal 3])
  let words := indexes.flatMap fun i =>
    encode (.int .isize false) (usizeScalarVal i)
  let slots := if indexes.isEmpty then List.replicate 8 .uninit else words
  { args := [.ptr (ptr 1), .slicePtr (ptr 3) (UInt64.ofNat indexes.length)]
    callerMem := ⟨[⟨1, 3, .shared, view, true⟩,
      ⟨2, 0, .shared, page.map (fun b => .init b none), true⟩,
      ⟨3, 3, .shared, slots, true⟩]⟩ }

private noncomputable def run : Nat → State → StepResult State TerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match evalStepV2 program s with
    | .step next => run n next
    | result => result

private noncomputable def call (q : Query) : StepResult State TerminalOut :=
  match initStateV2 program q with
  | .ok s => run 2200 s
  | .error k => .fault k

private noncomputable def result (q : Query) (pairs bytes : Nat) :
    StepResult State TerminalOut :=
  .done (.returned ⟨.tuple [usizeScalarVal pairs, usizeScalarVal bytes], q.callerMem⟩)

theorem admitted : program.bodies.all (BodyStaticAdmittedV2 program) = true :=
  by decide +kernel

example : ValidEntryArgsV2 body_0 (input [0, 2]) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : call (input []) = result (input []) 3 12 := by redb_kernel_refl

example : call (input [0, 2]) = result (input [0, 2]) 1 6 := by redb_kernel_refl

example : call (input [3]) = .done (.aborted (input [3]).callerMem) :=
  by redb_kernel_refl

end RetainedSequential
