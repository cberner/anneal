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

/-- The end of a run that had the arguments `args : tys` and changed the memory
from `before` to `after`. It entered a body that can break references. The root
of each allocation has the number of the allocation as its tag, and so have the
references and boxes to it in the words of other ones. -/
noncomputable def endState (tys : List MirTy) (args : List Val)
    (before after : List Allocation) (tmeta : TbTypeMeta := {}) : StateTb :=
  { frames := [], nextFrameId := 1, nextTag := 10
    tbState := after.foldl
      (fun tb a => miriInitAllocTree tb a.allocId a.allocId a.bytes.length)
      { frames := [], allocTrees := [] }
    memTags := after.flatMap fun a =>
      (List.range (a.bytes.length / 8)).filterMap fun i =>
        match a.bytes.drop (8 * i) with
        | .init _ (some to) :: _ => some ⟨a.allocId, 8 * i, to⟩
        | _ => none
    allocRootTags := after.map (fun a => (a.allocId, a.allocId))
    callerMem := ⟨before⟩
    mem := { nextAllocId := 9, allocations := after }
    run := {
      argTys := tys, args := args, tmeta := tmeta, mayBreakRefs := true } }

/-- A run may write a byte through `x: &mut u8` and return `x`. -/
theorem positive_sanity_run_end :
    let ty := endMut endByte
    let st := endState [ty] [endPtr 1] [endMemory 1 [1]] [endMemory 1 [2]]
    tbCallerSafe [] st (some (ty, endPtr 1, .ptrTag (some 1)))
      ⟨st.mem.allocations⟩ = true :=
  rfl

end GuardMutation
