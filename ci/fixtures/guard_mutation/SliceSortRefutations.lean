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
valid `&mut [T]` and an integer key in every element, and does not decide an
order that the library leaves unspecified.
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

/-- Guard `slice_sort_uninit`: an element needs a valid value. -/
theorem refute_slice_sort_uninit :
    sortEntriesV2 sortU8 [] 1 1 [.uninit] = .error .undefined :=
  rfl

/-- Guard `slice_sort_key_type`: the key is an integer of the type that the
element declares. -/
theorem refute_slice_sort_key_type :
    sortKeyRankV2 [] sortI8 (.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩) = none ∧
    sortKeyRankV2 [1] sortEntry (.tuple [.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩,
      .scalar ⟨.i8, false, BitVec.ofNat 128 2⟩]) = some 2 :=
  ⟨rfl, rfl⟩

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
