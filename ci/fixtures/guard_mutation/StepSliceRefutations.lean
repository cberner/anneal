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
import Trusted.MirSemantics.Step.CoreDispatchV2
import StepCoreDispatchSanity

/-!
# Leaf Guard Refutations for Calls That Return a Part of a Slice

Direct-call negative refutations for `Trusted.MirSemantics.Step.CoreDispatchV2`,
decoupled from `Boundary.lean` and `GuardRefuteBase.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Guard `step_v2_get_unchecked_index_out_elem`: `get_unchecked(0)` on `&[u8]`
returns no `&i8`. -/
theorem refute_step_v2_get_unchecked_index_out_elem :
    execCoreCallOp (v2MemOf { v2MutInit4Alloc with mutability := .shared })
      .sliceGetUncheckedIndex
      [(.ref .shared (.slice (.int .i8 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 2), (.int .isize false, v2UsizeVal 0)]
      (.ref .shared (.int .i8 true)) = .error .unsupported :=
  rfl

/-- One element of 24 bytes in allocation `1`, which holds an empty `Vec<u8>`:
capacity `0`, the dangling pointer `1`, and length `0`. -/
private noncomputable def tbVecSliceState : StateTb :=
  let zeros (n : Nat) : List AllocByte := List.replicate n (.init 0 none)
  let a : Allocation :=
    { allocId := 1, alignLog2 := 3, mutability := .mut,
      bytes := zeros 8 ++ (.init 1 none :: zeros 15), live := true }
  { frames := []
    nextFrameId := 2
    nextTag := 2
    tbState := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 24
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := ⟨[a]⟩
    mem := v2MemOf a }

/-- How `op` ends under Tree Borrows on the one element of `tbVecSliceState`,
taken as an `elem`, with the index or the middle `0`. -/
private noncomputable def tbOneElemCall (op : CoreCallOp) (elem dstTy : MirTy) :
    Option FaultKind :=
  match execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
      tbVecSliceState op
      [(.ref .mut (.slice elem), .slicePtr ⟨some 1, 0, .isize⟩ 1),
       (.int .isize false, v2UsizeVal 0)]
      [.ptrTag (some 1), .none] dstTy with
  | (.fault k, _, _) => some k
  | _ => none

/-- Anti-overreach canary: both calls run on an array of bytes. -/
theorem positive_tb_slice_elem_calls :
    let elem : MirTy := .array (.int .i8 false) 24
    let half : MirTy := .ref .mut (.slice elem)
    tbOneElemCall .sliceGetUncheckedIndex elem (.ref .mut elem) = none ∧
    tbOneElemCall (.sliceSplitAt .mut elem) elem (.tuple [half, half]) = none :=
  ⟨rfl, rfl⟩

/-- Guard `tb_get_unchecked_index_heap_elem`: under Tree Borrows,
`get_unchecked_mut` refuses an element that owns a heap buffer. -/
theorem refute_tb_get_unchecked_index_heap_elem :
    let elem : MirTy := .vec (.int .i8 false)
    tbOneElemCall .sliceGetUncheckedIndex elem (.ref .mut elem) =
      some .unsupported :=
  rfl

/-- Guard `tb_slice_split_at_heap_elem`: so does `split_at_mut`. -/
theorem refute_tb_slice_split_at_heap_elem :
    let elem : MirTy := .vec (.int .i8 false)
    let half : MirTy := .ref .mut (.slice elem)
    tbOneElemCall (.sliceSplitAt .mut elem) elem (.tuple [half, half]) =
      some .unsupported :=
  rfl

end GuardMutation
