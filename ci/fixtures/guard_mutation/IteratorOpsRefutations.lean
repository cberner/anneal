-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import IteratorOpsSanity

/-!
# Negative Refutations for the Operations of Iterators with Private State

Exercises the guards of `ci/guard_mutation/mir_iterator_ops.toml` in
`Trusted.MirSemantics.Iterators`: which types the operations take, that a slice
iterator refers to valid memory of its own, that `IntoIter` and `Drain` yield
each item of the array or `Vec` once, and that a dropped `Drain` repairs the
`Vec`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- An ordinary struct with the fields of a slice iterator. -/
private noncomputable def itOrdinary : MirTy :=
  .struct_ ⟨5, 16, 3, [0]⟩ [.ref .shared (.slice itU8)]

/-- `struct Pair(u8, u8)`, whose `Option` capture represents as an enum. -/
private noncomputable def itPair : MirTy :=
  .struct_ ⟨6, 2, 0, [0, 1]⟩ [itU8, itU8]

/-- An enum with the variants of `Option<elem>`. -/
private noncomputable def itEnum (elem : MirTy) : MirTy :=
  .adtEnum ⟨7, 3, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨71, 3, 0, []⟩ [], .struct_ ⟨72, 3, 0, [1]⟩ [elem]]

private noncomputable def itUnsupported :
    Except (Option FaultKind) (Val × List AllocByte) :=
  .error (some .unsupported)

private noncomputable def itUndefined :
    Except (Option FaultKind) (Val × List AllocByte) :=
  .error (some .undefined)

/-- Guards `iterator_items_left_enumerate`, `iterator_items_left_zip`,
`iterator_items_left_zip_three`, `iterator_items_left_chunks`,
`iterator_items_left_zero_width`, `iterator_items_left_array`,
`iterator_items_left_vec`, and `iterator_items_left_drain`: how many items each
iterator has left. A `Zip` ends with its shortest slice, and `ChunksExact`
leaves out a rest. -/
theorem refute_iterator_items_left :
    let s (n : UInt64) := Val.slicePtr (itPtr 1) n
    let w := iteratorUsize
    let left := fun vs => iteratorItemsLeft (.tuple vs)
    left [s 3] = some 3 ∧ left [s 3, w 9] = some 3 ∧
    left [s 3, s 2] = some 2 ∧ left [s 2, s 3] = some 2 ∧
    left [s 3, s 2, s 1] = some 1 ∧ left [s 1, s 2, s 3] = some 1 ∧
    left [s 7, w 3, .unit] = some 2 ∧ left [s 7, w 3, w 9] = some 2 ∧
    left [s 7, w 0, .unit] = none ∧
    left [w 1, w 4, itElements] = some 3 ∧
    left [w 1, w 3, itElements] = some 2 ∧
    left [.vec (itPtr 1) 4 3, w 1, .array []] = some 2 ∧
    left [.ptr (itPtr 1), w 1, w 3, w 5] = some 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Slice iterators -/

/-- Guards `iterator_size_hint_state`, `iterator_size_hint_valid`, and
`iterator_size_hint_windows`: `size_hint` reads the private state of an
iterator, not a struct with the same fields, and that state is valid. There are
two windows of width 2 on a slice of three elements, but the model has no hint
for a `Windows`. -/
theorem refute_iterator_size_hint :
    itResult 2 (itRun (itMem (itSliceBytes 1 3)) .sizeHint .shared itOrdinary
      itHint) = itUnsupported ∧
    itResult 2 (itRun (itMem (itSliceBytes 1 4)) .sizeHint .shared
      (itSlice .shared) itHint) = itUnsupported ∧
    itResult 2 (itRun
      { allocations := [itAlloc 1 3 (itWord 5 ++ itWord 6 ++ itWord 7),
          itAlloc 2 3 (itSliceBytes 0 3 ++ itWord 2)]
        nextAllocId := 3 } .sizeHint .shared
      (.struct_ ⟨4294967296, 24, 3, [0, 16]⟩
        [.ref .shared (.slice itUsize), .nonZero .isize false]) itHint) =
      itUnsupported :=
  ⟨rfl, rfl, rfl⟩

/-- Before Rev, the cursor can hold two pairs, a single pair with spare
capacity or no remaining pairs. Before Map, the entire buffer is available.
Neither shared query may move the cursor, accept a matching ordinary
struct or treat padding on a 32-bit target as a 64-bit cursor. -/
theorem refute_m2_cursor_hint :
    let pair := MirTy.struct_ ⟨7, 32, 3, [0, 16]⟩ [.range itUsize, .range itUsize]
    let page := MirTy.struct_ ⟨8, 16, 3, [0, 8]⟩ [itUsize, itUsize]
    let bound := MirTy.struct_ ⟨9, 40, 3, [0, 16]⟩ [page, itVecU8]
    let ranges := fun id => MirTy.struct_ ⟨id, 32, 3, [0, 24]⟩ [.vec pair, itUsize]
    let bounds := fun id => MirTy.struct_ ⟨id, 32, 3, [0]⟩ [.vec bound]
    let buf := List.replicate 64 (AllocByte.init 0 none)
    let row := itWord 5 ++ itWord 6 ++ itVecBytes 3 1 1 ++ List.replicate 40 .uninit
    let query := fun ty bytes data =>
      itResult 2 (itRun { allocations := [itAlloc 1 3 data, itAlloc 2 3 bytes,
          itAlloc 3 0 [.init 12 none]], nextAllocId := 4 } .sizeHint .shared ty itHint)
    let narrow := fun ty =>
      itResult 2 (@execIteratorOp littleEndian ilp32Layout
        { allocations := [], nextAllocId := 1 } .sizeHint [(.ref .shared ty, itRef 2)] itHint)
    let a := fun n i => itVecBytes 1 2 n ++ itWord i
    let b := itVecBytes 1 2 1 ++ List.replicate 8 .uninit
    let hint := fun n => Val.tuple [iteratorUsize n, .optionVal (some (iteratorUsize n))]
    query (ranges 4294967296) (a 2 1) buf = .ok (hint 1, a 2 1) ∧
    query (ranges 4294967296) (a 1 0) buf = .ok (hint 1, a 1 0) ∧
    query (ranges 4294967296) (a 2 2) buf = .ok (hint 0, a 2 2) ∧
    query (bounds 4294967297) b row = .ok (hint 1, b) ∧
    query (ranges 10) (a 2 1) buf = itUnsupported ∧
    query (bounds 11) b row = itUnsupported ∧
    query (ranges 4294967296) (a 2 3) buf = itUnsupported ∧
    narrow (ranges 4294967296) = itUnsupported ∧
    narrow (bounds 4294967297) = itUnsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `iterator_slice_next_back_state`, `iterator_slice_next_back_dst`, and
`iterator_slice_next_back_last`: `next_back` takes the last element of a slice
iterator, as a reference of the mutability of the slice. -/
theorem refute_iterator_next_back :
    itResult 2 (itRun (itMem (itSliceBytes 1 3)) .sliceNextBack .mut itOrdinary
      (.option (.ref .shared itU8))) = itUnsupported ∧
    itResult 2 (itRun (itMem (itSliceBytes 1 3)) .sliceNextBack .mut
      (itSlice .shared) (.option (.ref .mut itU8))) = itUnsupported ∧
    itResult 2 (itRun (itMem (itSliceBytes 1 3)) .sliceNextBack .mut
        (itSlice .shared) (.option (.ref .shared itU8))) =
      .ok (.optionVal (some (.ptr (itPtr 1 3))), itSliceBytes 1 2) :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `iterator_slice_nth_state`, `iterator_slice_nth_dst`,
`iterator_slice_nth_clamp`, and `iterator_slice_nth_store`: `nth` skips elements
of a slice iterator, and leaves the empty slice at the end of the slice when
there are too few. -/
theorem refute_iterator_nth :
    itResult 2 (itRun (itMem (itSliceBytes 1 3)) .sliceNth .mut itOrdinary
      (.option (.ref .shared itU8)) [(itUsize, iteratorUsize 1)]) =
      itUnsupported ∧
    itResult 2 (itRun (itMem (itSliceBytes 1 3)) .sliceNth .mut
      (itSlice .shared) (.option (.ref .mut itU8))
      [(itUsize, iteratorUsize 1)]) = itUnsupported ∧
    itResult 2 (itRun (itMem (itSliceBytes 1 3)) .sliceNth .mut
        (itSlice .shared) (.option (.ref .shared itU8))
        [(itUsize, iteratorUsize 1)]) =
      .ok (.optionVal (some (.ptr (itPtr 1 2))), itSliceBytes 3 1) ∧
    itResult 2 (itRun (itMem (itSliceBytes 1 3)) .sliceNth .mut
        (itSlice .shared) (.option (.ref .shared itU8))
        [(itUsize, iteratorUsize 7)]) =
      .ok (.optionVal none, itSliceBytes 4 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `iterator_cursor_valid` and `iterator_cursor_disjoint`: the slice of
the iterator lies in live memory, and apart from the iterator itself. -/
theorem refute_iterator_cursor_valid :
    itResult 2 (itRun (itMem (itSliceBytes 0 5)) .sliceNextBack .mut
      (itSlice .shared) (.option (.ref .shared itU8))) = itUnsupported ∧
    itResult 2 (itRun (itMem (itPtrBytes 2 ++ itWord 3)) .sliceNextBack .mut
      (itSlice .mut) (.option (.ref .mut itU8))) = itUnsupported :=
  ⟨rfl, rfl⟩

/-! ### `array::IntoIter` -/

/-- Guards `iterator_array_into_iter_item_ty`, `iterator_array_into_iter_len`,
`iterator_array_into_iter_start`, and `iterator_array_into_iter_stop`: the
iterator keeps the type of the elements and their number, and has all of them
left. -/
theorem refute_iterator_array_into_iter :
    itResult 1 (execIteratorOp (itMem []) .arrayIntoIter
        [(.array itU8 4, itElements)] (itArray)) =
      .ok (.tuple [iteratorUsize 0, iteratorUsize 4, itElements],
        itItems.bytes) ∧
    itResult 1 (execIteratorOp (itMem []) .arrayIntoIter
      [(.array itU8 4, itElements)] (itArray .bool)) = itUnsupported ∧
    itResult 1 (execIteratorOp (itMem []) .arrayIntoIter
      [(.array itU8 4, itElements)] (itArray itU8 5)) = itUnsupported :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `iterator_array_next_end` and `iterator_array_next_bounds`: `next`
yields no element from the end of the items on, and none outside of the array.
-/
theorem refute_iterator_array_next :
    itResult 2 (itRun (itMem (itArrayBytes 2 2)) .arrayNext .mut (itArray)
      (.option itU8)) = .ok (.optionVal none, itArrayBytes 2 2) ∧
    itResult 2 (itRun (itMem (itArrayBytes 4 5)) .arrayNext .mut (itArray)
      (.option itU8)) = itUnsupported :=
  ⟨rfl, rfl⟩

/-! ### `vec::IntoIter` -/

/-- Guards `iterator_vec_into_iter_zero_sized`,
`iterator_vec_into_iter_slot_size`, `iterator_vec_into_iter_slot_align`,
`iterator_vec_into_iter_item_ty`, and `iterator_vec_into_iter_valid`:
`into_iter` takes a valid `Vec` of the item type, whose items are not zero-sized
and have the layout of the slots in the state. -/
theorem refute_iterator_vec_into_iter :
    itResult 1 (execIteratorOp (itMem []) .vecIntoIter
      [(.vec .unit, .vec ⟨none, 1, .isize⟩ 0 2)] (itOwned .unit 0)) =
      itUnsupported ∧
    itResult 1 (execIteratorOp (itMem []) .vecIntoIter
      [(itVecU8, .vec (itPtr 1) 4 4)] (itOwned itU8 2)) = itUnsupported ∧
    itResult 1 (execIteratorOp (itMem []) .vecIntoIter
      [(.vec itPair, .vec (itPtr 1) 2 2)] (itOwned itPair 2 1)) =
      itUnsupported ∧
    itResult 1 (execIteratorOp (itMem []) .vecIntoIter
      [(itVecU8, .vec (itPtr 1) 4 4)] (itOwned .bool)) = itUnsupported ∧
    itResult 1 (execIteratorOp (itMem []) .vecIntoIter
      [(itVecU8, .vec (itPtr 1) 4 5)] (itOwned)) = itUnsupported ∧
    itResult 1 (execIteratorOp (itMem []) .vecIntoIter
        [(.vec itPair, .vec (itPtr 1) 2 2)] (itOwned itPair 2)) =
      .ok (.tuple [.vec (itPtr 1) 2 2, iteratorUsize 0, .array []],
        itItems.bytes) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The state `IntoIter` with one item, a `Box<u8>` in allocation `aid`. -/
private noncomputable def itBoxMem (aid : AllocId) : MemoryState :=
  { allocations := [itAlloc 1 3 (itPtrBytes aid),
      itAlloc 2 3 (itVecBytes 1 1 1 ++ itWord 0), itAlloc 4 0 [.init 7 none]]
    nextAllocId := 5 }

/-- Guards `iterator_item_init` and `iterator_item_owned`: an item that moves
out of the buffer is a valid value, whose own buffers are live and are not the
buffer that it came from. -/
theorem refute_iterator_item_valid :
    itResult 2 (itRun
      { allocations := [itAlloc 1 0 [.uninit],
          itAlloc 2 3 (itVecBytes 1 1 1 ++ itWord 0)]
        nextAllocId := 3 } .vecNext .mut (itOwned) (.option itU8)) =
      itUndefined ∧
    itResult 2 (itRun (itBoxMem 9) .vecNext .mut (itOwned (.box itU8) 8 3)
      (.option (.box itU8))) = itUnsupported ∧
    itResult 2 (itRun (itBoxMem 1) .vecNext .mut (itOwned (.box itU8) 8 3)
      (.option (.box itU8))) = itUnsupported ∧
    itResult 2 (itRun (itBoxMem 4) .vecNext .mut (itOwned (.box itU8) 8 3)
        (.option (.box itU8))) =
      .ok (.optionVal (some (.boxPtr (itPtr 4) none)),
        itVecBytes 1 1 1 ++ itWord 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `iterator_vec_next_end`: `next` yields no element from the end of the
items on. -/
theorem refute_iterator_vec_next_end :
    itResult 2 (itRun (itMem (itOwnedBytes 2 2)) .vecNext .mut (itOwned)
      (.option itU8)) = .ok (.optionVal none, itOwnedBytes 2 2) :=
  rfl

/-- Guards `iterator_item_dst_option`, `iterator_item_dst_enum_shape`, and
`iterator_item_dst_enum_native`: the item goes to an `Option` of the item type,
as capture represents it. -/
theorem refute_iterator_item_dst :
    itResult 2 (itRun (itMem (itOwnedBytes 4 1)) .vecNext .mut (itOwned)
      (.option .bool)) = itUnsupported ∧
    itResult 2 (itRun (itMem (itVecBytes 1 2 2 ++ itWord 0)) .vecNext .mut
      (itOwned itPair 2) (itEnum .bool)) = itUnsupported ∧
    itResult 2 (itRun (itMem (itOwnedBytes 4 1)) .vecNext .mut (itOwned)
      (itEnum itU8)) = itUnsupported ∧
    itResult 2 (itRun (itMem (itVecBytes 1 2 2 ++ itWord 0)) .vecNext .mut
        (itOwned itPair 2) (itEnum itPair)) =
      .ok (.adtVal 1 (.tuple [.tuple [.scalar ⟨.i8, false, BitVec.ofNat 128 10⟩,
          .scalar ⟨.i8, false, BitVec.ofNat 128 20⟩]]),
        itVecBytes 1 2 2 ++ itWord 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### `vec::Drain` -/

/-- Run `Vec::drain` with the range `first..stop` on the `Vec` in allocation 3,
which has four elements. -/
private noncomputable def itRunDrain (first stop : UInt64) (item : MirTy := itU8) :
    CoreCallOutcome :=
  execIteratorOp (itDrainMem 4 0 0 0) .vecDrain
    [(.ref .mut itVecU8, itRef 3), (.range itUsize, .range first stop)]
    (itDrain item)

/-- Guards `iterator_vec_drain_order`, `iterator_vec_drain_end`,
`iterator_vec_drain_item_ty`, `iterator_vec_drain_zero_sized`, and
`iterator_vec_drain_shortens`: `drain` panics unless the range lies in the
`Vec`, and shortens the `Vec` to the elements before the range. -/
theorem refute_iterator_drain :
    itResult 3 (itRunDrain 3 1) = .error none ∧
    itResult 3 (itRunDrain 1 5) = .error none ∧
    itResult 3 (itRunDrain 1 3 .bool) = itUnsupported ∧
    itResult 3 (execIteratorOp
      { allocations := [itAlloc 3 3
          (encodeVecHandleV2 profileV2TargetEndian ⟨none, 1, .isize⟩ 0 2)]
        nextAllocId := 4 } .vecDrain
      [(.ref .mut (.vec .unit), itRef 3), (.range itUsize, .range 0 1)]
      (itDrain .unit)) = itUnsupported ∧
    itResult 3 (itRunDrain 1 3) =
      .ok (.tuple [itRef 3, iteratorUsize 1, iteratorUsize 3, iteratorUsize 1],
        itVecBytes 1 4 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `union { u8, Pad }` of two bytes, for a `Pad` of alignment 2 with a `u8`. -/
private noncomputable def itUnion : MirTy :=
  .union_ ⟨8, 2, 1, [0, 0]⟩ [itU8, .struct_ ⟨9, 2, 1, [0]⟩ [itU8]]

/-- Guard `iterator_item_union_padding`: an iterator moves an item out by a
typed copy. That of a union leaves out the byte that no field has data in. -/
theorem refute_iterator_item_union_padding :
    let items := itAlloc 1 1 itItems.bytes
    let mem (state : List AllocByte) : MemoryState :=
      { allocations := [items, itAlloc 2 3 state], nextAllocId := 3 }
    let state (next : UInt8) := itVecBytes 1 2 2 ++ itWord next
    itResult 2 (itRun (mem (state 1)) .vecNext .mut (itOwned itUnion 2 1)
      (.option itUnion)) =
      .ok (.optionVal (some (.bytes [.init 30 none, .uninit])), state 2) :=
  rfl

/-- Guard `iterator_drain_next_end`: `next` yields none of the elements after
the range. -/
theorem refute_iterator_drain_next_end :
    itResult 1 (itRun (itDrainMem 1 3 3 1) .drainNext .mut (itDrain)
      (.option itU8)) = .ok (.optionVal none, itItems.bytes) :=
  rfl

/-- The `Vec<Box<u8>>` in allocation 3 with no elements, a buffer with a `Box`
in allocation 4, and a `Drain` with that item left. -/
private noncomputable def itBoxDrainMem : MemoryState :=
  { allocations := [itAlloc 1 3 (itPtrBytes 4),
      itAlloc 2 3 (itPtrBytes 3 ++ itWord 0 ++ itWord 1 ++ itWord 0),
      itAlloc 3 3 (itVecBytes 1 1 0), itAlloc 4 0 [.init 7 none]]
    nextAllocId := 5 }

/-- Guards `iterator_drain_drop_items` and `iterator_drain_drop_tail`: a dropped
`Drain` drops the items that are left, and moves the elements after the range
back into the `Vec`. -/
theorem refute_iterator_drain_drop :
    (match itRun itBoxDrainMem .drainDrop .mut (itDrain (.box itU8)) .unit with
      | .ok _ m => (findAllocation 4 m.allocations).map (·.live)
      | _ => none) = some false ∧
    itResult 1 (itRun (itDrainMem 1 2 3 1) .drainDrop .mut (itDrain) .unit) =
      .ok (.unit, [10, 40, 30, 40].map (fun b => .init b none)) ∧
    itResult 3 (itRun (itDrainMem 1 2 3 1) .drainDrop .mut (itDrain) .unit) =
      .ok (.unit, itVecBytes 1 4 2) :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `iterator_drain_drop_no_buffer_items` and
`iterator_drain_drop_no_buffer_tail`: a `Vec` that has not allocated has neither
an item to drop nor a tail to move. -/
theorem refute_iterator_drain_drop_no_buffer :
    itResult 3 (itRun (itNoBufferDrainMem 1 0) .drainDrop .mut (itDrain)
      .unit) = itUnsupported ∧
    itResult 3 (itRun (itNoBufferDrainMem 0 1) .drainDrop .mut (itDrain)
      .unit) = itUnsupported :=
  ⟨rfl, rfl⟩

end GuardMutation
