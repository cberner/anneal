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

namespace RingRun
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

private noncomputable def query (b : Body) (back : Bool) : Query :=
  let width := Val.optionVal (some (usizeScalarVal 1))
  let view := Val.tuple [.slicePtr (ptr 2) 10, width, width, usizeScalarVal 3]
  let ring := Val.tuple [.vec (ptr 5) 4 0, usizeScalarVal 0]
  let buffer := Val.tuple [ring, .vec (ptr 6) 8 0]
  { args := [.ptr (ptr 4), .ptr (ptr 3), .slicePtr (ptr 7) 1, .bool back]
    callerMem := ⟨[
      ⟨2, 0, .shared, bytes [1, 0, 3, 0, 4, 5, 6, 7, 8, 9], true⟩,
      ⟨3, 3, .shared, header b 2 view, true⟩,
      ⟨4, 3, .mut, header b 1 buffer, true⟩,
      ⟨5, 3, .mut, List.replicate 128 .uninit, true⟩,
      ⟨6, 0, .mut, List.replicate 8 .uninit, true⟩,
      ⟨7, 3, .shared, encode (.int .isize false) (usizeScalarVal 1), true⟩]⟩ }

-- Three one-byte pairs. Remove index one by value through the
-- optional reference. Either extension writes the remaining values in
-- key order. Prepending writes the last two slots of the ring.
private noncomputable def expected (back : Bool) : CallerMemory :=
  let b := SequentialMir.body_0
  let ring := Val.tuple [.vec (ptr 5) 4 (if back then 0 else 2), usizeScalarVal 2]
  let buffer := Val.tuple [ring, .vec (ptr 6) 8 4]
  let spare := List.replicate 64 AllocByte.uninit
  let pairs := [0, 1, 1, 2, 2, 3, 3, 4].flatMap fun n =>
    encode (.int .isize false) (usizeScalarVal n)
  ⟨(query b back).callerMem.allocations.map fun a =>
    match a.allocId with
    | 4 => { a with bytes := header b 1 buffer }
    | 5 => { a with bytes := if back then pairs ++ spare else spare ++ pairs }
    | 6 => { a with bytes := bytes [4, 7, 6, 9] ++ List.replicate 4 .uninit }
    | _ => a⟩

private noncomputable def run (p : Program) : Nat → State → StepResult State TerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match evalStepV2 p s with
    | .step t => run p n t
    | other => other

private noncomputable def call (back : Bool) :=
  let p := { SequentialMir.program with entryDefId := 0 }
  match initStateV2 p (query SequentialMir.body_0 back) with
  | .ok s => run p 4000 s
  | .error k => StepResult.fault k

example : SequentialMir.program.bodies.all (MirBodyAdmittedV2 SequentialMir.program) = true :=
  by decide +kernel

example : Captured.program.bodies.all (MirBodyAdmittedTb Captured.program) = true :=
  by decide +kernel

example : ValidEntryArgsTb Captured.body_0 (query Captured.body_0 false) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : call false = .done (.returned ⟨.unit, expected false⟩) :=
  by redb_kernel_refl

example : call true = .done (.returned ⟨.unit, expected true⟩) :=
  by redb_kernel_refl

end RingRun
