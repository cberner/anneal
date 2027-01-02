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
# Negative Refutations for the Writes of Library Calls

The end of a run finds a write to a place that the caller shares by what the
write did to a reference of the caller (`tbWitness`). So each call that writes
to memory must make a write access for exactly the bytes that Rust writes. The
guards `tb_ptr_copy_nonoverlapping_checks_tb_access`, `tb_raw_store_is_write`,
`tb_raw_masked_store_is_write`, `step_v2_tb_adt_option_take_writes_tb_access`,
`page_plan_push_buffer`, `page_plan_push_length`, `page_vector_push_extent`,
`page_builder_resize_tag`, `page_range_next_start`, `page_arc_clone_write`,
`m2_deque_header_capacity`, and `tb_place_store_is_write` are about the other
writes of such calls.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

private abbrev swByte : MirTy := .int .i8 false
private abbrev swWord : MirTy := .int .isize false
private noncomputable def swNumber (w : IntWidth) (n : Nat) : Val :=
  .scalar ⟨w, false, BitVec.ofNat 128 n⟩

/-- Allocation 1 is a slice iterator with one element left, in allocation 2.
The first byte of the length, at offset 8, also serves as a cell or another
place for a byte. -/
private noncomputable def swMemory : List Allocation :=
  let word (n : Nat) (to : Option AllocId) : List AllocByte :=
    .init (UInt8.ofNat n) to :: List.replicate 7 (.init 0 to)
  [{ allocId := 1, alignLog2 := 3, mutability := .mut
     bytes := word 0 (some 2) ++ word 1 none },
    { allocId := 2, alignLog2 := 3, mutability := .mut, bytes := word 5 none }]

/-- The root of each allocation of `memory` has the number of the allocation as
its tag. `slots` are the pointers in memory. -/
private noncomputable def swState (memory : List Allocation)
    (slots : List MemPtrTag) : StateTb :=
  { frames := [], nextFrameId := 1, nextTag := 10
    tbState := memory.foldl
      (fun tb a => miriInitAllocTree tb a.allocId a.allocId a.bytes.length)
      { frames := [], allocTrees := [] }
    memTags := slots
    allocRootTags := memory.map (fun a => (a.allocId, a.allocId))
    callerMem := ⟨memory⟩
    mem := { nextAllocId := memory.length + 1, allocations := memory } }

/-- Which of the bytes `offs` of allocation `aid` the caller can still read
through its witness after the call `op`. Empty if the call does not return. A
reborrow of a mutable reference does not count as a write here. In a captured
program it does, which would hide that the call makes none. -/
private noncomputable def swReadsAt (st : StateTb) (aid : AllocId)
    (offs : List Nat) (op : CoreCallOp) (args : List (MirTy × Val))
    (tags : List TbTagVal) (dst : MirTy)
    (facts : MiriTypeFacts := { isFreeze := true }) : List Bool :=
  match execCoreCallTb { implicitWrites := false } 0 facts
      (st.mem.allocations.foldl tbWitness st) op args tags dst with
  | (.ok _ _, _, st) =>
    match tbLookupRootTag aid st.run.witnesses,
        miriFindAllocTree? aid st.tbState.allocTrees with
    | some tag, some tree =>
      offs.map (fun off => tree.segments.all (fun seg =>
        !miriSegmentOverlaps off 1 seg ||
          match miriFindTagEntry? tag seg.entries with
          | some entry => !miriPermIsDisabled entry.loc.perm
          | none => false))
    | _, _ => []
  | _ => []

/-- `swReadsAt` for the bytes 0, 8, and 9 of allocation 1 of `swMemory`, if the
first argument is a pointer to its byte `off`. -/
private noncomputable def swReads (op : CoreCallOp) (self : MirTy)
    (args : List (MirTy × Val)) (dst : MirTy) (off : UInt64 := 8)
    (facts : MiriTypeFacts := { isFreeze := true }) : List Bool :=
  swReadsAt (swState swMemory [⟨1, 0, 2⟩]) 1 [0, 8, 9] op
    ((self, .ptr ⟨some 1, off, .isize⟩) :: args)
    (.ptrTag (some 1) :: args.map (fun _ => .none)) dst facts

private noncomputable def swCell : MirTy :=
  .struct_ ⟨21, 1, 0, [0]⟩ [.struct_ ⟨22, 1, 0, [0]⟩ [swByte]]

/-- Guard `tb_cell_write_is_write`: `Cell::set` and `Cell::replace`. -/
theorem refute_tb_cell_write :
    let facts : MiriTypeFacts :=
      { isFreeze := false, freezeSpans := [⟨0, 1, false⟩] }
    let value := [(swByte, swNumber .i8 7)]
    let reads (op : CoreCallOp) (args : List (MirTy × Val)) (dst : MirTy) :=
      swReads op (.ref .shared swCell) args dst (facts := facts)
    reads (.cellSet swByte) value .unit = [true, false, true] ∧
      reads (.cellReplace swByte) value swByte = [true, false, true] ∧
      reads (.cellGet swByte) [] swByte = [true, true, true] := by
  decide +kernel

/-- Guard `tb_mem_replace_is_write`: `mem::replace`. -/
theorem refute_tb_mem_replace :
    swReads (.memReplace swByte) (.ref .mut swByte)
      [(swByte, swNumber .i8 7)] swByte = [true, false, true] := by
  decide +kernel

/-- Guard `tb_maybe_uninit_write_is_write`: `MaybeUninit::write`. -/
theorem refute_tb_maybe_uninit_write :
    let uninit : MirTy := .union_ ⟨23, 1, 0, [0, 0]⟩
      [.unit, .struct_ ⟨24, 1, 0, [0]⟩ [swByte]]
    swReads (.maybeUninitWrite swByte) (.ref .mut uninit)
      [(swByte, swNumber .i8 7)] (.ref .mut swByte) = [true, false, true] := by
  decide +kernel

/-- Guard `tb_slice_next_is_write`: `slice::Iter::next`, which moves the start
of the iterator. Rust does not write the end of the slice in the other word,
where the model has the length. -/
theorem refute_tb_slice_next :
    let iterator : MirTy := .struct_ ⟨4294967297, 16, 3, [0]⟩
      [.ref .shared (.slice swWord)]
    let item : MirTy := .adtEnum ⟨25, 8, 3, .isize, true, [0, 1], 0, .isize,
        false, 0, 18446744073709551615, .niche 1 0 0 0⟩
      [.struct_ ⟨26, 8, 3, []⟩ [],
        .struct_ ⟨27, 8, 3, [0]⟩ [.ref .shared swWord]]
    swReads .sliceNext (.ref .mut iterator) [] item (off := 0) =
      [false, true, true] := by
  decide +kernel

/-! ## Owners of a buffer -/

/-- `swReadsAt` for the capacity, the pointer, and the length of a `Vec` in
allocation 1. If it has a capacity, its buffer is allocation 2. An element has
`size` bytes and the alignment `2 ^ align`. Allocation 3 has a byte for the
call. -/
private noncomputable def swVec (elem : MirTy) (size align cap len : Nat)
    (op : CoreCallOp) (args : List (MirTy × Val))
    (tag : TbTagVal := .none) (dst : MirTy := .unit) : List Bool :=
  let buf : PtrVal :=
    if Nat.beq cap 0 then ⟨none, 16, .isize⟩ else ⟨some 2, 0, .isize⟩
  let alloc (id : AllocId) (align : Nat) (bytes : List AllocByte) :
      Allocation :=
    { allocId := id, alignLog2 := align, mutability := .mut, bytes := bytes }
  let header := encodeVecHandleV2 .little buf (UInt64.ofNat cap)
    (UInt64.ofNat len)
  let st := swState
    [alloc 1 3 header,
      alloc 2 align (List.replicate (size * cap) (.init 0 none)),
      alloc 3 0 [.init 7 none]]
    (if Nat.beq cap 0 then [] else [⟨1, 8, 2⟩])
  swReadsAt st 1 [0, 8, 16] op
    ((.ref .mut (.vec elem), .ptr ⟨some 1, 0, .isize⟩) :: args)
    (.ptrTag (some 1) :: args.map (fun _ => tag)) dst

private abbrev swRange : MirTy := .range swWord

/-- Guard `tb_vec_pop_is_write`: `Vec::pop` writes the length. -/
theorem refute_tb_vec_pop :
    let item : MirTy := .adtEnum ⟨28, 24, 3, .isize, true, [0, 1], 0, .i64,
        false, 0, 1, .direct⟩
      [.struct_ ⟨29, 24, 3, []⟩ [], .struct_ ⟨30, 24, 3, [8]⟩ [swRange]]
    swVec swRange 16 3 1 1 .vecPop [] .none item = [true, true, false] := by
  decide +kernel

/-- Guard `tb_vec_push_growth_is_write`: a `push` that grows the buffer writes
the capacity and the pointer. -/
theorem refute_tb_vec_push_growth :
    swVec swRange 16 3 0 0 .vecPush [(swRange, .range 0 0)] =
      [false, false, false] := by
  decide +kernel

/-- Guard `tb_vec_reserve_is_write`: so does a `reserve` that does. -/
theorem refute_tb_vec_reserve :
    swVec swByte 1 0 0 0 .vecReserve [(swWord, swNumber .isize 1)] =
      [false, false, true] := by
  decide +kernel

/-- Guard `tb_vec_resize_is_write`: `resize` writes the length, also if that
stays the same. -/
theorem refute_tb_vec_resize :
    let resize (len : Nat) := swVec swByte 1 0 2 1 .vecResize
      [(swWord, swNumber .isize len), (swByte, swNumber .i8 7)]
    resize 1 = [true, true, false] ∧ resize 2 = [true, true, false] := by
  decide +kernel

/-- Guard `tb_vec_extend_is_write`: `extend_from_slice` writes the length. -/
theorem refute_tb_vec_extend :
    swVec swByte 1 0 2 1 .vecExtendFromSlice
      [(.ref .shared (.slice swByte), .slicePtr ⟨some 3, 0, .isize⟩ 1)]
      (.ptrTag (some 3)) = [true, true, false] := by
  decide +kernel

/-- Guard `tb_vec_append_is_write`: so does `extend` with another `Vec`, even
if that is empty. -/
theorem refute_tb_vec_append :
    let child : MirTy := .struct_ ⟨31, 48, 4, [40, 0, 16]⟩
      [.struct_ ⟨32, 8, 3, [0]⟩ [.int .i64 false], .int .i128 false,
        .option (.vec swByte)]
    swVec child 48 4 0 0 .vecExtendMove
      [(.vec child, .vec ⟨none, 16, .isize⟩ 0 0)] (.ptrTag none) =
      [true, true, false] := by
  decide +kernel

/-- Guard `tb_vec_words_is_write`: `clear` writes the length, and `mem::take`
all three words. -/
theorem refute_tb_vec_words :
    swVec swWord 8 3 2 1 .vecClearWord [] = [true, true, false] ∧
      swVec swWord 8 3 2 1 .vecTakeWord [] .none (.vec swWord) =
        [false, false, false] := by
  decide +kernel

/-- Guard `tb_path_push_growth_is_write`: a `push` of a cursor frame that grows
the buffer writes the capacity and the pointer. -/
theorem refute_tb_path_push_growth :
    let frame : MirTy := .struct_ ⟨35, 16, 3, [0, 8]⟩
      [.opaqueHandle ⟨36, 8, 3, []⟩, swWord]
    swVec frame 16 3 0 0 .vecPushPath
      [(frame, .tuple [.bytes (List.replicate 8 (.init 1 none)),
        swNumber .isize 0])] = [false, false, false] := by
  decide +kernel

/-- Guards `tb_slice_reverse_first_is_write` and
`tb_slice_reverse_second_is_write`: `reverse` writes both words of a pair, but
not the one in the middle. -/
theorem refute_tb_slice_reverse :
    let st := swState
      [{ allocId := 1, alignLog2 := 3, mutability := .mut
         bytes := List.replicate 24 (.init 0 none) }] []
    swReadsAt st 1 [0, 8, 16] .sliceReverseWord
      [(.ref .mut (.slice swWord), .slicePtr ⟨some 1, 0, .isize⟩ 3)]
      [.ptrTag (some 1)] .unit = [false, true, false] := by
  decide +kernel

/-- Guards `tb_deque_slot_is_write` and `tb_deque_header_is_write`:
`VecDeque::push_front` writes the slot of the element, which is the last one of
an empty buffer, and the start and the length of the deque. -/
theorem refute_tb_deque_push :
    let pair : MirTy := .struct_ ⟨33, 32, 3, [0, 16]⟩ [swRange, swRange]
    let slot : MirTy := .union_ ⟨34, 32, 3, [0, 0]⟩ [.unit, .array swWord 4]
    let deque : MirTy := .struct_ ⟨8589934594, 32, 3, [0, 24]⟩
      [.vec slot, swWord]
    let alloc (id : AllocId) (bytes : List AllocByte) : Allocation :=
      { allocId := id, alignLog2 := 3, mutability := .mut, bytes := bytes }
    let st := swState
      [alloc 1 (encodeVecHandleV2 .little ⟨some 2, 0, .isize⟩ 2 0 ++
          List.replicate 8 (.init 0 none)),
        alloc 2 (List.replicate 64 .uninit)]
      [⟨1, 8, 2⟩]
    let reads (aid : AllocId) (offs : List Nat) :=
      swReadsAt st aid offs .dequePushFront
        [(.ref .mut deque, .ptr ⟨some 1, 0, .isize⟩),
          (pair, .tuple [.range 1 2, .range 3 4])]
        [.ptrTag (some 1), .none] .unit
    reads 2 [0, 32] = [true, false] ∧
      reads 1 [0, 8, 16, 24] = [true, true, false, false] := by
  decide +kernel

end GuardMutation
