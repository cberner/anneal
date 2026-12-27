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

namespace WindowCheck
open Trusted.MirAst Trusted.MirSemantics Captured

private def ptr (i : Nat) : PtrVal := ⟨some i, 0, .isize⟩

private noncomputable def encode (ty : MirTy) (v : Val) :=
  match encodeValV2 profileV2TargetEndian ty v with
  | .ok bs => bs
  | .error _ => []

private noncomputable def query (width last : Nat) : Query :=
  let data := [1, 5, 3, last].flatMap fun x =>
    encode (.int .isize false) (usizeScalarVal x)
  { args := [.slicePtr (ptr 1) 4, usizeScalarVal width]
    callerMem := ⟨[⟨1, 3, .shared, data, true⟩]⟩ }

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

theorem admitted : program.bodies.all (BodyStaticAdmittedV2 program) = true :=
  by decide +kernel

-- The first predicate rejects (5, 3). The second must start
-- at (3, last), without repeating or skipping any windows.
example : call 0 (query 2 4) =
    .done (.returned ⟨.bool true, (query 2 4).callerMem⟩) :=
  by redb_kernel_refl

example : call 0 (query 2 6) =
    .done (.returned ⟨.bool false, (query 2 6).callerMem⟩) :=
  by redb_kernel_refl

example : call 0 (query 1 4) = .done (.aborted (query 1 4).callerMem) :=
  by redb_kernel_refl

example : call 0 (query 0 4) = .done (.aborted (query 0 4).callerMem) :=
  by redb_kernel_refl

end WindowCheck
