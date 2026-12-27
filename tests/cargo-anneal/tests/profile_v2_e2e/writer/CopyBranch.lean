-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Trusted.Framework.Instances
import SequentialMir
import RedbKernel

namespace CopyBranch
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework SequentialMir

private def ptr (i : Nat) : PtrVal := ⟨some i, 0, .isize⟩

private noncomputable def encode (ty : MirTy) (v : Val) :=
  match encodeValV2 profileV2TargetEndian ty v with
  | .ok bs => bs
  | .error _ => []

private def number (i : Nat) : Val :=
  .tuple [.scalar ⟨.i32, false, 0⟩, .scalar ⟨.i32, false, BitVec.ofNat 128 i⟩,
    .scalar ⟨.i8, false, 0⟩]

private def child (i checksum : Nat) : Val :=
  .tuple [number i, .scalar ⟨.i128, false, BitVec.ofNat 128 checksum⟩]

-- A root with two children. The offset entry is present only
-- for a variable-width separator.
private def bytes (fixed : Bool) : List UInt8 :=
  [2, 0, 1, 0, 0, 0, 0, 0] ++
  [10] ++ List.replicate 15 0 ++ [11] ++ List.replicate 15 0 ++
  [7, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0] ++
  (if fixed then [] else [62, 0, 0, 0]) ++ [55, 66]

private noncomputable def input (fixed full : Bool) (service : Nat := 6) : Query :=
  let width := Val.optionVal (if fixed then some (usizeScalarVal 2) else none)
  let owner := encode ty_7 (.tuple [
    .vec (ptr 2) 2 (if full then 2 else 0), .vec (ptr 3) 1 (if full then 1 else 0),
    usizeScalarVal (if full then 2 else 0), width, .tuple [], .tuple []])
  let children := if full then encode ty_1 (child 7 10) ++ encode ty_1 (child 9 11)
    else List.replicate 64 .uninit
  let off : Nat := if fixed then 56 else 60
  let key := Val.slicePtr ⟨some 5, UInt64.ofNat off, .isize⟩ 2
  let keys := if full then encode ty_4 (.adtVal 0 (.tuple [key]))
    else List.replicate 24 .uninit
  let view := encode ty_8 (.tuple [.ptr (ptr service), usizeScalarVal 1, width])
  { args := [.ptr (ptr 1), .ptr (ptr 4)]
    callerMem := ⟨[⟨1, 3, .mut, owner, true⟩, ⟨2, 4, .mut, children, true⟩,
      ⟨3, 3, .mut, keys, true⟩, ⟨4, 3, .shared, view, true⟩,
      ⟨5, 0, .shared, (bytes fixed).map (fun x => .init x none), true⟩,
      ⟨6, 3, .shared, List.replicate 32 (.init 0 none), true⟩]⟩ }

-- The capture harness checks that the sole external method is
-- PageImpl::memory. This instance of the read contract maps handle
-- 6 to the entire initialized immutable allocation 5. The service
-- preserves the caller's memory, including the builder's buffers.
private noncomputable def step (fixed : Bool) (s : State) :
    StepResult State TerminalOut :=
  match startStubCallV2 program s with
  | none => evalStepV2 program s
  | some (b, .step next) =>
    match next.frames with
    | f :: caller :: rest =>
      match extractImmediateArgs ((f.locals.drop 1).take b.argumentCount) with
      | some [.ptr ⟨some 6, 0, .isize⟩] =>
        let v := Val.slicePtr (ptr 5) (UInt64.ofNat (bytes fixed).length)
        evalReturnToCallerV2 program b ⟨[], .return_, false⟩
          { f with locals := [.immediate (some v)] } caller rest next.mem s.callerMem
      | _ => .fault .unsupported
    | _ => .fault .unsupported
  | some _ => .fault .unsupported

private noncomputable def run (fixed : Bool) :
    Nat → State → StepResult State TerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match step fixed s with
    | .step t => run fixed n t
    | result => result

private noncomputable def call (fixed : Bool) :=
  match initStateV2 program (input fixed false) with
  | .ok s => run fixed 1200 s
  | .error k => StepResult.fault k

theorem admitted : program.bodies.all (MirBodyAdmittedV2 program) = true :=
  by decide +kernel

example : ValidEntryArgsV2 body_0 (input true false) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : ¬ValidEntryArgsV2 body_0 (input false false 99) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : call true = .done (.returned ⟨.unit, (input true true).callerMem⟩) :=
  by redb_kernel_refl

example : call false = .done (.returned ⟨.unit, (input false true).callerMem⟩) :=
  by redb_kernel_refl

end CopyBranch
