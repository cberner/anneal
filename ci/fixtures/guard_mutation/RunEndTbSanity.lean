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
import Trusted.MirSemantics.RunEndTb

/-!
# Positive Sanity Check for the End of a Tree Borrows Run in Guard-Mutation CI

States at the end of a run, and a check that an ordinary run may end on every
single-guard mutant of `Trusted/MirSemantics/RunEndTb.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

-- The machine on which these guards are checked.
attribute [instance] littleEndian
attribute [instance] lp64Layout

def endByte : MirTy := .int .i8 false

def endMut (ty : MirTy) : MirTy := .ref .mut ty

def endShared (ty : MirTy) : MirTy := .ref .shared ty

def endPtr (aid : AllocId) (off : UInt64 := 0) : Val :=
  .ptr ⟨some aid, off, .isize⟩

def endBox (aid : AllocId) : Val := .boxPtr ⟨some aid, 0, .isize⟩ none

def endMemory (aid : AllocId) (bytes : List UInt8)
    (mutability : Mutability := .mut) (live : Bool := true) : Allocation :=
  { allocId := aid, alignLog2 := 0, mutability := mutability
    bytes := bytes.map (fun b => .init b none), live := live }

/-- The bytes of a reference or a `Box` to byte `off` of allocation `to`. -/
def endPtrBytes (to : AllocId) (off : UInt8 := 0) : List AllocByte :=
  .init off (some to) :: List.replicate 7 (.init 0 (some to))

/-- Allocation `aid` with a reference or a `Box` to byte `off` of allocation
`to`. -/
def endSlot (aid to : AllocId) (off : UInt8 := 0) : Allocation :=
  { allocId := aid, alignLog2 := 3, mutability := .mut
    bytes := endPtrBytes to off }

/-- The references and boxes in the words of the allocations `memory`. The tag
of each is the number of the allocation that it points to. -/
noncomputable def endSlots (memory : List Allocation) : List MemPtrTag :=
  memory.flatMap fun a =>
    (List.range (a.bytes.length / 8)).filterMap fun i =>
      match a.bytes.drop (8 * i) with
      | .init _ (some to) :: _ => some ⟨a.allocId, 8 * i, to⟩
      | _ => none

/-- The end of a run that had the arguments `args : tys` and changed the memory
from `before` to `after`. It entered a body that can break references. The root
of each allocation has the number of the allocation as its tag, and so have the
references and boxes to it in the arguments and in other allocations. It also is
the witness of the caller (`tbWitness`), which no write ends here. -/
noncomputable def endState (tys : List MirTy) (args : List Val)
    (before after : List Allocation) (tmeta : TbTypeMeta := {}) : StateTb :=
  let roots := after.map (fun a => (a.allocId, a.allocId))
  { frames := [], nextFrameId := 1, nextTag := 10
    tbState := after.foldl
      (fun tb a => miriInitAllocTree tb a.allocId a.allocId a.bytes.length)
      { frames := [], allocTrees := [] }
    memTags := endSlots after
    allocRootTags := roots
    callerMem := ⟨before⟩
    mem := { nextAllocId := 9, allocations := after }
    run := {
      argTys := tys, args := args
      argTags := args.map (tbStampValFromRoots roots)
      memTags := endSlots before, tmeta := tmeta, mayBreakRefs := true
      witnesses := roots } }

/-- How a run ends. -/
inductive RunEnd where
  | returned
  | unwound
  | aborted
  | unsupported
  | other

def endOf : StepResult StateTb (TerminalOut × StateTb) → RunEnd
  | .done (.returned _, _) => .returned
  | .done (.unwound _, _) => .unwound
  | .done (.aborted _, _) => .aborted
  | .fault .unsupported => .unsupported
  | _ => .other

/-- `fn(flag: &mut bool) -> ret { .. }` -/
def endBody (ret : MirTy) : Body :=
  { argumentCount := 1
    identity := "guard::end_run"
    locals := [ret, endMut .bool]
    basicBlocks := [{ statements := [], terminator := .return_ }] }

/-- Only the second body has a raw pointer. -/
def endProgram (ret : MirTy) : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    hasLocalPanicHandler := false
    bodies := [endBody ret, { endBody ret with
      locals := [ret, endMut .bool, .rawPtr .mut .bool] }] }

/-- The end of a run that set `*flag` to `byte`. -/
noncomputable def flagState (byte : UInt8) : StateTb :=
  let st := endState [endMut .bool] [endPtr 1] [endMemory 1 [1]]
    [endMemory 1 [byte]]
  { st with
    nextFrameId := 2
    tbState :=
      { st.tbState with frames := [{ frameId := 1, protectedTags := [] }] } }

/-- A run may write a byte through `x: &mut u8` and return `x`. -/
theorem positive_sanity_run_end :
    let ty := endMut endByte
    let st := endState [ty] [endPtr 1] [endMemory 1 [1]] [endMemory 1 [2]]
    tbCallerSafe [] st (some (ty, endPtr 1, .ptrTag (some 1)))
      ⟨st.mem.allocations⟩ = true :=
  rfl

/-- A run may write through the reference in `x: &mut &mut u8`, which has a tag
of its own then (`tbTrackPointers`). That is so in every state of the run, and
at its end. -/
theorem positive_sanity_run_end_tracked :
    let ty := endMut (endMut endByte)
    let memory (byte : UInt8) := [endSlot 1 2, endMemory 2 [byte]]
    let start := tbTrackPointers (endState [ty] [endPtr 1] (memory 1) (memory 2))
    (match tbAccessMem start (some 2) (tbLookupMemTag 1 0 start.memTags) 0 1
        .write with
      | .ok st => tbUsesKept [] st &&
        tbCallerSafe [] st none ⟨st.mem.allocations⟩
      | .error _ => false) = true :=
  rfl

/-- A run may read the buffer of the `Vec` in `x: &Vec<u8>`. Its caller has a
witness for each allocation then (`tbWitness`). -/
theorem positive_sanity_run_end_shared :
    let ty := endShared (.vec endByte)
    let memory := [{ endMemory 1 [] with
        alignLog2 := 3
        bytes := encodeVecHandleV2 .little ⟨some 2, 0, .isize⟩ 2 1 },
      endMemory 2 [1, 1]]
    let st := endState [ty] [endPtr 1] memory memory
    let start := memory.foldl tbWitness
      { st with run := { st.run with witnesses := [] } }
    (match tbAccessMem start (some 2) (some 2) 0 1 .read with
      | .ok st => tbUsesKept [] st && tbCallerSafe [] st none ⟨memory⟩
      | .error _ => false) = true :=
  rfl

end GuardMutation
