-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import SequentialMir
import Captured
import Trusted.Framework.Instances
import RedbKernel

namespace ReleasePage
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework SequentialMir

private def ptr (i : Nat) : PtrVal := ⟨some i, 0, .isize⟩

private noncomputable def encode (ty : MirTy) (v : Val) :=
  match encodeValV2 profileV2TargetEndian ty v with
  | .ok bs => bs
  | .error _ => []

private def page : Val :=
  .tuple [.scalar ⟨.i32, false, 0⟩, .scalar ⟨.i32, false, 9⟩,
    .scalar ⟨.i8, false, 0⟩]

private def arguments : List Val :=
  [.ptr (ptr 1), .ptr (ptr 2), .ptr (ptr 3), .ptr (ptr 4)]

private def owner : Val :=
  .tuple (arguments ++ [.unit, .unit, .tuple [.unit]])

private noncomputable def input (make : Bool) (count : UInt8 := 1)
    (buffer : Nat := 5) (queued : Bool := false) (cap : UInt64 := 1) : Query :=
  let queue := encode (.vec ty_1) (.vec (ptr buffer) cap (if queued then 1 else 0))
  let storage := if queued then encode ty_1 page else List.replicate 12 .uninit
  let zero := AllocByte.init 0 none
  let word := fun n => AllocByte.init n none :: List.replicate 7 zero
  let arc := word count ++ word 1 ++ List.replicate 48 zero
  { args := if make then arguments else [.ptr (ptr 7), page]
    callerMem := ⟨[
      ⟨1, 4, .mut, encode ty_5 (.adtVal 0 (.tuple [])), true⟩,
      ⟨2, 3, .shared, List.replicate 24 zero, true⟩,
      ⟨3, 3, .mut, queue, true⟩,
      ⟨4, 3, .shared, encode ty_0 (.tuple [.ptr (ptr 6)]), true⟩,
      ⟨5, 2, .mut, storage, true⟩,
      ⟨6, 3, .mut, arc, true⟩] ++
        if make then [] else [⟨7, 3, .mut, encode ty_7 owner, true⟩]⟩ }

private def releaseArgs : List Val → Bool
  | [.ptr ⟨some 2, 0, .isize⟩, .tuple [.scalar ⟨.i32, false, 0⟩,
      .scalar ⟨.i32, false, 9⟩, .scalar ⟨.i8, false, 0⟩],
      .ptr ⟨some 6, 16, .isize⟩] => true
  | _ => false

-- The sole external operation is PageAllocator::free_if_uncommitted.
-- Page 9 belongs to allocator 2, and allocation 6 holds the transaction's
-- tracker. The service reports the release and leaves the caller's bytes
-- alone. The pinned allocator decides whether to queue the page.

theorem admitted : program.bodies.all (MirBodyAdmittedV2 program) = true :=
  by decide +kernel

private noncomputable def step (freed : Bool) (p : Program) (s : State) :
    StepResult State TerminalOut :=
  match startStubCallV2 p s with
  | none => evalStepV2 p s
  | some (b, .step next) =>
    match next.frames with
    | f :: caller :: rest =>
      match extractImmediateArgs ((f.locals.drop 1).take b.argumentCount) with
      | some vs =>
        if !releaseArgs vs then .fault .unsupported else
        evalReturnToCallerV2 p b ⟨[], .return_, false⟩
          { f with locals := [.immediate (some (.bool freed))] }
          caller rest next.mem s.callerMem
      | _ => .fault .unsupported
    | _ => .fault .unsupported
  | some _ => .fault .unsupported

private noncomputable def run (freed : Bool) (p : Program) :
    Nat → State → StepResult State TerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match step freed p s with
    | .step t => run freed p n t
    | result => result

private noncomputable def call (make freed : Bool) :=
  let p := entryProgForBody program (if make then 1 else 0)
  match initStateV2 p (input make) with
  | .ok s => run freed p 100 s
  | .error k => StepResult.fault k

example : ValidEntryArgsV2 body_0 (input false) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : ¬ValidEntryArgsV2 body_0 (input false 0) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : ¬ValidEntryArgsV2 body_0 (input false 1 6) := by
  unfold ValidEntryArgsV2
  decide +kernel

-- A zero-capacity vector still cannot claim the tracker's allocation.
example : ¬ValidEntryArgsV2 body_0 (input false 1 6 false 0) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : call true true = .done (.returned ⟨owner, (input true).callerMem⟩) :=
  by redb_kernel_refl

example : call false true =
    .done (.returned ⟨.unit, (input false).callerMem⟩) :=
  by redb_kernel_refl

example : call false false =
    .done (.returned ⟨.unit, (input false 1 5 true).callerMem⟩) :=
  by redb_kernel_refl

namespace Borrow
open Captured
theorem admittedTb :
    Captured.program.bodies.all (MirBodyAdmittedTb Captured.program) = true :=
  by decide +kernel

-- The production Tree Borrows query rule accepts a single shared
-- handle returning usize. Here a test service supplies the bool for
-- free_if_uncommitted after the ordinary call checks and retagging.
-- These examples check both continuations under that assumption.
example : readOnlyQueryTb Captured.program Captured.body_4 = false := rfl

private noncomputable def finishRelease (freed : Bool) (p : Program)
    (next : StateTb) :
    StepResult StateTb TerminalOut :=
  match next.frames with
  | f :: caller :: rest =>
    match f.frame.locals, f.localTags with
    | .immediate none :: args, .none :: _ =>
      match extractImmediateArgs args with
      | some vs =>
        if !releaseArgs vs then .fault .unsupported else
        let done := { f with frame :=
          { f.frame with locals := .immediate (some (.bool freed)) :: args } }
        let s := { next with frames := done :: caller :: rest }
        match evalReturnToCallerTb tbProgramMeta p Captured.body_4
            { statements := [], terminator := .return_ } done caller rest s with
        | .step u => .step u
        | .fault k => .fault k
        | .done _ => .fault .unsupported
      | _ => .fault .unsupported
    | _, _ => .fault .unsupported
  | _ => .fault .unsupported

private noncomputable def step (freed : Bool) (p : Program) (s : StateTb) :
    StepResult StateTb TerminalOut :=
  let ordinary := evalStepTbWith p tbProgramMeta 0 s
  match s.frames with
  | f :: rest =>
    if Nat.beq f.frame.defId 2 && Nat.beq f.frame.blockIdx 0 &&
        f.pending.isNone then
      match Trusted.MirSemantics.getElem? Captured.body_2.basicBlocks 0 with
      | some bb =>
        if Nat.beq f.frame.stmtIdx bb.statements.length && !bb.cleanup then
          match bb.terminator with
          | .call 4 args dst tgt uw =>
            match evalCallWithTb (StubBodyStaticAdmittedTb p)
                tbProgramMeta p Captured.body_2 f rest s 4 args dst tgt uw with
            | .step next => finishRelease freed p next
            | .done (out, _) => .done out
            | .fault k => .fault k
          | _ => .fault .unsupported
        else ordinary
      | none => .fault .unsupported
    else ordinary
  | _ => ordinary

private noncomputable def run (freed : Bool) (p : Program) :
    Nat → StateTb → StepResult StateTb TerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match step freed p s with
    | .step t => run freed p n t
    | result => result

private noncomputable def call (make freed : Bool) :=
  let p := entryProgForBody Captured.program (if make then 1 else 0)
  match initStateTbWith p tbProgramMeta (input make) with
  | .ok s => run freed p 100 s
  | .error k => StepResult.fault k

example : call true true = .done (.returned ⟨owner, (input true).callerMem⟩) :=
  by redb_kernel_refl

example : call false true =
    .done (.returned ⟨.unit, (input false).callerMem⟩) :=
  by redb_kernel_refl

example : call false false =
    .done (.returned ⟨.unit, (input false 1 5 true).callerMem⟩) :=
  by redb_kernel_refl

example : ¬ValidEntryArgsTb Captured.body_0 (input false 1 6 false 0) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : ¬ValidEntryArgsTb Captured.body_0 (input false 0) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

end Borrow
end ReleasePage
