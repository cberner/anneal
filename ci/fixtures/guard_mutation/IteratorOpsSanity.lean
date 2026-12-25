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
import Trusted.MirSemantics.Iterators

/-!
# Leaf Positive Sanity Check for `Trusted.MirSemantics.Iterators`

Holds shared helpers and positive canaries for `IteratorOpsRefutations.lean`,
importing only `Trusted.MirSemantics.Iterators` (no `Step` or `Boundary`
dependency).
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

attribute [instance] littleEndian
attribute [instance] lp64Layout

noncomputable def itU8 : MirTy := .int .i8 false
noncomputable def itUsize : MirTy := .int .isize false
noncomputable def itVecU8 : MirTy := .vec itU8

/-- The state of a `core::slice::Iter` or `IterMut` over `elem`. -/
noncomputable def itSlice (mu : Mutability) (elem : MirTy := itU8) : MirTy :=
  .struct_ ⟨4294967296, 16, 3, [0]⟩ [.ref mu (.slice elem)]

/-- The state of an `array::IntoIter<elem, n>` over at most eight bytes. -/
noncomputable def itArray (elem : MirTy := itU8) (n : Nat := 4) : MirTy :=
  .struct_ ⟨4294967299, 24, 3, [0, 8, 16]⟩ [itUsize, itUsize, .array elem n]

/-- The state of a `vec::IntoIter<elem>`, whose items have `size` bytes and the
alignment `2 ^ align`. -/
noncomputable def itOwned (elem : MirTy := itU8) (size : Nat := 1)
    (align : Nat := 0) : MirTy :=
  .struct_ ⟨4294967297, 32, 3, [0, 24, 32]⟩
    [.vec (.struct_ ⟨1, size, align, []⟩ []), itUsize, .array elem 0]

/-- The state of a `vec::Drain<elem>`. -/
noncomputable def itDrain (elem : MirTy := itU8) : MirTy :=
  .struct_ ⟨4294967298, 32, 3, [0, 8, 16, 24]⟩
    [.ref .mut (.vec elem), itUsize, itUsize, itUsize]

/-- `(usize, Option<usize>)`, the result of `size_hint`. -/
noncomputable def itHint : MirTy :=
  .struct_ ⟨2, 24, 3, [0, 8]⟩ [itUsize, .option itUsize]

/-- The bytes of a small `usize`. -/
noncomputable def itWord (n : UInt8) : List AllocByte :=
  .init n none :: List.replicate 7 (.init 0 none)

/-- The bytes of a pointer to byte `off` of allocation `aid`. -/
noncomputable def itPtrBytes (aid : AllocId) (off : UInt8 := 0) :
    List AllocByte :=
  .init off (some aid) :: List.replicate 7 (.init 0 (some aid))

/-- The bytes of a `Vec` in allocation `aid`. -/
noncomputable def itVecBytes (aid : AllocId) (cap len : UInt64) :
    List AllocByte :=
  encodeVecHandleV2 profileV2TargetEndian ⟨some aid, 0, .isize⟩ cap len

noncomputable def itAlloc (aid : AllocId) (align : Nat) (bytes : List AllocByte)
    (mutability : Mutability := .mut) : Allocation :=
  { allocId := aid, alignLog2 := align, mutability := mutability, bytes := bytes
    live := true }

/-- The elements 10, 20, 30, and 40 in allocation 1. -/
noncomputable def itItems : Allocation :=
  itAlloc 1 0 ([10, 20, 30, 40].map (fun b => .init b none))

/-- `itItems` next to the iterator with the bytes `state` in allocation 2. -/
noncomputable def itMem (state : List AllocByte)
    (mutability : Mutability := .mut) : MemoryState :=
  { allocations := [itItems, itAlloc 2 3 state mutability], nextAllocId := 4 }

/-- A pointer to allocation `aid`. -/
noncomputable def itPtr (aid : AllocId) (off : UInt64 := 0) : PtrVal :=
  ⟨some aid, off, .isize⟩

noncomputable def itRef (aid : AllocId) : Val := .ptr (itPtr aid)

/-- Run an operation on the iterator of type `ty` in allocation 2. -/
noncomputable def itRun (m : MemoryState) (op : IteratorOp) (mu : Mutability)
    (ty dst : MirTy) (args : List (MirTy × Val) := []) : CoreCallOutcome :=
  execIteratorOp m op ((.ref mu ty, itRef 2) :: args) dst

/-- The value of an outcome and the bytes of allocation `aid` after it, or the
fault. `none` stands for a panic. -/
noncomputable def itResult (aid : AllocId) :
    CoreCallOutcome → Except (Option FaultKind) (Val × List AllocByte)
  | .ok v m =>
    match findAllocation aid m.allocations with
    | some a => .ok (v, a.bytes)
    | none => .error (some .undefined)
  | .fault k => .error (some k)
  | .panicked => .error none

/-- The bytes of a slice iterator over `len` elements from byte `off` of
allocation 1. -/
noncomputable def itSliceBytes (off len : UInt8) : List AllocByte :=
  itPtrBytes 1 off ++ itWord len

/-- The array `[10, 20, 30, 40]`. -/
noncomputable def itElements : Val :=
  .array ([10, 20, 30, 40].map fun n => .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩)

/-- The bytes of an `array::IntoIter` over `itElements` with the items
`next..stop`. -/
noncomputable def itArrayBytes (next stop : UInt8) : List AllocByte :=
  itWord next ++ itWord stop ++ itItems.bytes ++ List.replicate 4 .uninit

/-- The bytes of a `vec::IntoIter` with the items `next..stop`. -/
noncomputable def itOwnedBytes (stop : UInt64) (next : UInt8) :
    List AllocByte :=
  itVecBytes 1 4 stop ++ itWord next

/-- The `Vec` in allocation 3 with `len` of the elements of allocation 1, and in
allocation 2 a `vec::Drain` of it with the items `next..stop` and `tail`
elements after them. -/
noncomputable def itDrainMem (len : UInt64) (next stop tail : UInt8) :
    MemoryState :=
  { allocations := [itItems,
      itAlloc 2 3 (itPtrBytes 3 ++ itWord next ++ itWord stop ++ itWord tail),
      itAlloc 3 3 (itVecBytes 1 4 len)]
    nextAllocId := 4 }

/-- In allocation 3 an empty `Vec` that has not allocated, and in allocation 2 a
`vec::Drain` of it with the items `0..stop` and `tail` elements after them. -/
noncomputable def itNoBufferDrainMem (stop tail : UInt8) : MemoryState :=
  { allocations := [
      itAlloc 2 3 (itPtrBytes 3 ++ itWord 0 ++ itWord stop ++ itWord tail),
      itAlloc 3 3
        (encodeVecHandleV2 profileV2TargetEndian ⟨none, 1, .isize⟩ 0 0)]
    nextAllocId := 4 }

/-- `Some(n)` for a `u8`. -/
noncomputable def itSome (n : Nat) : Val :=
  .optionVal (some (.scalar ⟨.i8, false, BitVec.ofNat 128 n⟩))

/-- `size_hint` counts the elements that are left, `next_back` on an empty slice
yields nothing, and `nth(0)` yields the first element. -/
theorem sanity_slice_iterator_ops :
    itResult 2 (itRun (itMem (itSliceBytes 1 3)) .sizeHint .shared
        (itSlice .shared) itHint) =
      .ok (.tuple [iteratorUsize 3, .optionVal (some (iteratorUsize 3))],
        itSliceBytes 1 3) ∧
    itResult 2 (itRun (itMem (itSliceBytes 4 0)) .sliceNextBack .mut
        (itSlice .mut) (.option (.ref .mut itU8))) =
      .ok (.optionVal none, itSliceBytes 4 0) ∧
    itResult 1 (itRun (itMem (itSliceBytes 1 3)) .sliceNth .mut
        (itSlice .shared) (.option (.ref .shared itU8))
        [(itUsize, iteratorUsize 0)]) =
      .ok (.optionVal (some (.ptr (itPtr 1 1))), itItems.bytes) :=
  ⟨rfl, rfl, rfl⟩

/-- An `array::IntoIter` starts at the first element of the array, `next` moves
one item out, and `size_hint` counts the others. -/
theorem sanity_array_iterator_ops :
    itResult 1 (execIteratorOp (itMem []) .arrayIntoIter
        [(.array itU8 4, itElements)] (itArray)) =
      .ok (.tuple [iteratorUsize 0, iteratorUsize 4, itElements],
        itItems.bytes) ∧
    itResult 2 (itRun (itMem (itArrayBytes 1 4)) .arrayNext .mut (itArray)
        (.option itU8)) = .ok (itSome 20, itArrayBytes 2 4) ∧
    itResult 2 (itRun (itMem (itArrayBytes 1 4)) .sizeHint .shared (itArray)
        itHint) =
      .ok (.tuple [iteratorUsize 3, .optionVal (some (iteratorUsize 3))],
        itArrayBytes 1 4) :=
  ⟨rfl, rfl, rfl⟩

/-- A `vec::IntoIter` starts at the first element of the `Vec`, and `next` moves
one item out. -/
theorem sanity_owned_iterator_ops :
    itResult 1 (execIteratorOp (itMem []) .vecIntoIter
        [(itVecU8, .vec (itPtr 1) 4 4)] (itOwned)) =
      .ok (.tuple [.vec (itPtr 1) 4 4, iteratorUsize 0, .array []],
        itItems.bytes) ∧
    itResult 2 (itRun (itMem (itOwnedBytes 4 1)) .vecNext .mut (itOwned)
        (.option itU8)) = .ok (itSome 20, itOwnedBytes 4 2) :=
  ⟨rfl, rfl⟩

/-- A `vec::Drain` of the elements `1..3` yields the first of them. A dropped
`Drain` that ends with the `Vec` leaves it as it is, as does one of a `Vec` that
has not allocated. -/
theorem sanity_drain_ops :
    itResult 1 (execIteratorOp (itDrainMem 4 0 0 0) .vecDrain
        [(.ref .mut itVecU8, itRef 3),
          (.range itUsize, .range 1 3)] (itDrain)) =
      .ok (.tuple [itRef 3, iteratorUsize 1, iteratorUsize 3, iteratorUsize 1],
        itItems.bytes) ∧
    itResult 2 (itRun (itDrainMem 1 1 3 1) .drainNext .mut (itDrain)
        (.option itU8)) =
      .ok (itSome 20, itPtrBytes 3 ++ itWord 2 ++ itWord 3 ++ itWord 1) ∧
    itResult 3 (itRun (itDrainMem 1 2 4 0) .drainDrop .mut (itDrain) .unit) =
      .ok (.unit, itVecBytes 1 4 1) ∧
    itResult 3 (itRun (itNoBufferDrainMem 0 0) .drainDrop .mut (itDrain)
        .unit) =
      .ok (.unit,
        encodeVecHandleV2 profileV2TargetEndian ⟨none, 1, .isize⟩ 0 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

end GuardMutation
