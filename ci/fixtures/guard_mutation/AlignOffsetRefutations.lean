-- Copyright 2027 The Fuchsia Authors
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
import Trusted.MirSemantics.CoreContracts

/-!
# Negative Refutations for `align_offset`

Exercises the guards of `ci/guard_mutation/mir_align_offset.toml` in
`Trusted/MirSemantics/CoreContracts.lean`. The model does not know the address
of an allocation, so `<*const T>::align_offset` has a choice of results
(`execPtrAlignOffsetOutcome`). Each theorem says which ones there are, or which
calls the model refuses. `StepAlignOffsetRefutations` has the steps.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

attribute [local instance] littleEndian
attribute [local instance] lp64Layout

private def aoUsize : MirTy := .int .isize false

private def aoByte : MirTy := .int .i8 false

private def aoU16 : MirTy := .int .i16 false

private def aoMax : Nat := Nat.pow 2 64 - 1

private noncomputable def aoNum (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

/-- Allocation `1` has the alignment 8, and allocation `2` only 2. -/
private def aoMem : MemoryState :=
  { allocations := [
      { allocId := 1, alignLog2 := 3, mutability := .mut
        bytes := List.replicate 16 (.init 0 none) },
      { allocId := 2, alignLog2 := 1, mutability := .mut
        bytes := List.replicate 16 (.init 0 none) }]
    nextAllocId := 3 }

private def aoPtr (aid : Option AllocId) (offset : UInt64) : PtrVal :=
  ⟨aid, offset, .isize⟩

/-! ## The results -/

/-- Guards `align_offset_least`, `align_offset_solves`, `align_offset_known`,
and `align_offset_unknown`: a result is the least number of elements that leads
to an aligned address. The address of an allocation is known modulo its
alignment, and nothing is known of an allocation that the memory does not
have. -/
theorem refute_align_offset_fits :
    let fits (p : PtrVal) (stride c : Nat) :=
      ptrAlignOffsetFits aoMem p stride 8 c
    fits (aoPtr (some 1) 3) 1 5 = true ∧ fits (aoPtr (some 1) 3) 1 13 = false ∧
      fits (aoPtr (some 1) 2) 2 3 = true ∧ fits (aoPtr (some 1) 2) 2 7 = false ∧
      fits (aoPtr (some 1) 0) 0 0 = true ∧ fits (aoPtr (some 1) 0) 0 1 = false ∧
      fits (aoPtr (some 1) 3) 1 4 = false ∧ fits (aoPtr none 3) 1 4 = false ∧
      fits (aoPtr none 3) 1 5 = true ∧
      fits (aoPtr (some 2) 0) 1 6 = true ∧ fits (aoPtr (some 2) 0) 1 5 = false ∧
      fits (aoPtr (some 9) 0) 1 3 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `align_offset` of a byte pointer, for the alignment `align`. -/
private noncomputable def aoExec (align : Nat) (c : Choice)
    (ptrTy : MirTy := .rawPtr .shared aoByte) (pointee : MirTy := aoByte)
    (dstTy : MirTy := aoUsize)
    (alignArg : MirTy × Val := (aoUsize, aoNum align)) : CoreCallOutcome :=
  execPtrAlignOffsetOutcome aoMem .shared pointee
    [(ptrTy, .ptr (aoPtr (some 1) 3)), alignArg] dstTy c

/-- Guards `align_offset_power_of_two`, `align_offset_failure`,
`align_offset_mutability`, `align_offset_pointee`, `align_offset_result_type`,
and `align_offset_sized`: the call panics unless the alignment is a power of
two. A choice that does not fit means that it returns `usize::MAX`. -/
theorem refute_align_offset_outcome :
    aoExec 8 5 = .ok (aoNum 5) aoMem ∧ aoExec 8 4 = .ok (aoNum aoMax) aoMem ∧
      aoExec 0 0 = .panicked ∧ aoExec 6 0 = .panicked ∧
      aoExec 8 5 (ptrTy := .rawPtr .mut aoByte) = .fault .unsupported ∧
      aoExec 8 5 (ptrTy := .rawPtr .shared aoU16) = .fault .unsupported ∧
      aoExec 8 5 (dstTy := .int .isize true) = .fault .unsupported ∧
      aoExec 8 5 (ptrTy := .rawPtr .shared (.slice aoByte))
        (pointee := .slice aoByte) = .fault .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `choice_op_align_offset` and `choice_align_offset_every`: the call
has a choice of results, and each number is a choice. -/
theorem refute_align_offset_choice :
    let op : CoreCallOp := .ptrAlignOffset .shared aoByte
    isChoiceOpV2 op = true ∧ choiceAdmittedV2 op 0 = true ∧
      choiceAdmittedV2 op 63 = true ∧ choiceAdmittedV2 .fmtWriteStr 2 = true ∧
      choiceAdmittedV2 .fmtWriteStr 3 = false ∧
      choiceAdmittedV2 (.ptrNull .shared aoByte) 0 = true ∧
      choiceAdmittedV2 (.ptrNull .shared aoByte) 1 = false ∧
      isChoiceOpV2 (.ptrNull .shared aoByte) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end GuardMutation
