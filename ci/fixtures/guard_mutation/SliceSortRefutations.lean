-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import SliceSortSanity

/-!
# Negative Refutations for Sorting a Slice by an Integer Key

Exercises the guards of `ci/guard_mutation/mir_slice_sort.toml`: a sort needs a
valid `&mut [T]` and an integer key in every element. It does not decide an
order that the library leaves unspecified, nor what the library does with the
bytes of an element that are not part of its value.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- `struct Entry { key: u8, value: u8 }`. -/
private noncomputable def sortEntry : MirTy :=
  .struct_ ⟨1, 2, 0, [0, 1]⟩ [sortU8, sortU8]

/-- Guard `slice_sort_receiver`: the empty slice too needs a non-null
reference. -/
theorem refute_slice_sort_receiver :
    execSliceSortByKey MemoryState.empty []
      [(.ref .mut (.slice sortU8), .slicePtr ⟨none, 0, .isize⟩ 0)] .unit =
      .fault .undefined :=
  rfl

/-- Guard `slice_sort_zero_sized`: a slice of zero-sized elements needs no
allocation, and to sort it is no undefined behavior. -/
theorem refute_slice_sort_zero_sized :
    execSliceSortByKey MemoryState.empty []
      [(.ref .mut (.slice .unit), .slicePtr ⟨none, 1, .isize⟩ 2)] .unit =
      .fault .unsupported :=
  rfl

/-- Guard `slice_sort_uninit`: an element needs a valid value. The library does
not look at every element as a value of its type, so another one is no undefined
behavior. The reference to the slice does not promise a valid value in an
`UnsafeCell`. -/
theorem refute_slice_sort_uninit :
    sortEntriesV2 sortU8 [] 1 1 [.uninit] = .error .unsupported ∧
    let elem := MirTy.struct_ ⟨3, 2, 0, [0, 1]⟩ [sortU8, .unsafeCell .bool]
    execSliceSortByKey (sortMemory (sortBytes [1, 7, 2, 0])) [0]
      (sortSlice elem 2) .unit = .fault .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `slice_sort_key_type`: the key is an integer of the type that the
element declares. -/
theorem refute_slice_sort_key_type :
    sortKeyRankV2 [] sortI8 (.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩) = none ∧
    sortKeyRankV2 [1] sortEntry (.tuple [.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩,
      .scalar ⟨.i8, false, BitVec.ofNat 128 2⟩]) = some 2 :=
  ⟨rfl, rfl⟩

/-- `struct Padded { key: u8, value: u16 }`, whose second byte is padding. -/
private noncomputable def sortPadded : MirTy :=
  .struct_ ⟨2, 4, 1, [0, 2]⟩ [sortU8, .int .i16 false]

/-- `struct Shared { key: u8, value: Word }` for `union Word { a: u8, b: Pad }`
with a `Pad` of alignment 2 that has a `u8`. The last byte is padding, because
no field of the union has data in it. -/
private noncomputable def sortUnion : MirTy :=
  .struct_ ⟨4, 4, 1, [0, 2]⟩ [sortU8, .union_ ⟨5, 2, 1, [0, 0]⟩
    [sortU8, .struct_ ⟨6, 2, 1, [0]⟩ [sortU8]]]

/-- Guards `slice_sort_padding` and `slice_sort_union_padding`: a typed copy of
an element does not keep the bytes of its padding, also in a union, and a copy
of its bytes does. -/
theorem refute_slice_sort_padding :
    let sort (elem : MirTy) (pad last : AllocByte) := execSliceSortByKey
      (sortMemory [.init 2 none, pad, .init 3 none, last,
        .init 1 none, pad, .init 5 none, last])
      [0] (sortSlice elem 2) .unit
    let sorted (last : AllocByte) := sortMemory
      [.init 1 none, .uninit, .init 5 none, last,
        .init 2 none, .uninit, .init 3 none, last]
    sort sortPadded (.init 7 none) (.init 4 none) = .fault .unsupported ∧
    sort sortPadded .uninit (.init 4 none) = .ok .unit (sorted (.init 4 none)) ∧
    sort sortUnion .uninit (.init 4 none) = .fault .unsupported ∧
    sort sortUnion .uninit .uninit = .ok .unit (sorted .uninit) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `slice_sort_provenance`: a typed copy of an integer does not keep the
provenance of its bytes. -/
theorem refute_slice_sort_provenance :
    sortEntriesV2 sortU8 [] 1 1 [.init 0 (some 1)] = .error .unsupported :=
  rfl

/-- Guard `slice_sort_short`: the library leaves a slice of one element as it
is, with every byte of its padding. -/
theorem refute_slice_sort_short :
    let mem := sortMemory (sortBytes [1, 2, 3, 4])
    execSliceSortByKey mem [0] (sortSlice sortPadded 1) .unit = .ok .unit mem :=
  rfl

/-- Guard `slice_sort_tie`: two different elements with the same key have no
specified order. Two equal elements have only one. -/
theorem refute_slice_sort_tie :
    execSliceSortByKey (sortMemory (sortBytes [1, 2, 1, 3])) [0]
        (sortSlice sortEntry 2) .unit = .fault .unsupported ∧
    execSliceSortByKey (sortMemory (sortBytes [1, 2, 0, 3, 1, 2])) [0]
        (sortSlice sortEntry 3) .unit =
      .ok .unit (sortMemory (sortBytes [0, 3, 1, 2, 1, 2])) :=
  ⟨rfl, rfl⟩

/-- Guard `slice_sort_tie_provenance`: pointers to different allocations are
different elements. -/
theorem refute_slice_sort_tie_provenance :
    sameAllocBytesV2 [.init 0 (some 1)] [.init 0 (some 2)] = false ∧
    sameAllocBytesV2 [.init 0 (some 1)] [.init 0 (some 1)] = true :=
  ⟨rfl, rfl⟩

end GuardMutation
