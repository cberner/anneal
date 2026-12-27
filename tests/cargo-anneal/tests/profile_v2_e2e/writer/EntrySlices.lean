-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RedbKernel
import Init.NotationExtra
import SequentialMir
import Captured
import Trusted.Framework.Instances

namespace EntryRun
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

private def ptr (i : Nat) : PtrVal := ⟨some i, 0, .isize⟩
private def bytes (ns : List UInt8) := ns.map fun n => AllocByte.init n none
private noncomputable def encode (ty : MirTy) (v : Val) :=
  match encodeValV2 profileV2TargetEndian ty v with
  | .ok bs => bs
  | _ => []

private noncomputable def header (b : Body) (i : Nat) (v : Val) :=
  match Trusted.MirSemantics.getElem? b.locals i with
  | some (.ref _ ty) => encode ty v
  | _ => []

private noncomputable def query (b : Body) : Query :=
  let ring := Val.tuple [.vec (ptr 5) 4 3, usizeScalarVal 2]
  let buffer := Val.tuple [ring, .vec (ptr 6) 4 4]
  let pair := fun i => [i, i + 1, i + 1, i + 2].flatMap fun n =>
    encode (.int .isize false) (usizeScalarVal n)
  { args := [.ptr (ptr 4)]
    callerMem := ⟨[
      ⟨4, 3, .shared, header b 1 buffer, true⟩,
      ⟨5, 3, .mut, pair 2 ++ List.replicate 64 .uninit ++ pair 0, true⟩,
      ⟨6, 0, .mut, bytes [4, 7, 6, 9], true⟩]⟩ }

private def expected := Val.tuple [
  .slicePtr ⟨some 5, 96, .isize⟩ 1, .slicePtr (ptr 5) 1, .tuple [.ptr (ptr 4)]]

private noncomputable def run (p : Program) : Nat → State → StepResult State TerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match evalStepV2 p s with
    | .step t => run p n t
    | other => other

private noncomputable def call :=
  let p := { SequentialMir.program with entryDefId := 1 }
  match initStateV2 p (query SequentialMir.body_1) with
  | .ok s => run p 100 s
  | .error k => StepResult.fault k

private noncomputable def runTb (p : Program) : Nat → StateTb → StepResult StateTb TerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match evalStepTbWith p Captured.tbProgramMeta 0 s with
    | .step t => runTb p n t
    | other => other

private noncomputable def callTb :=
  let p := { Captured.program with entryDefId := 1 }
  match initStateTbWith p Captured.tbProgramMeta (query Captured.body_1) with
  | .ok s => runTb p 100 s
  | .error k => StepResult.fault k

example : call = .done (.returned ⟨expected, (query SequentialMir.body_1).callerMem⟩) :=
  by redb_kernel_refl

example : callTb = .done (.returned ⟨expected, (query Captured.body_1).callerMem⟩) :=
  by redb_kernel_refl

end EntryRun
