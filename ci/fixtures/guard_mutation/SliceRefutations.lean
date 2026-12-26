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
import Trusted.MirSemantics.SliceContracts
import SliceContractsSanity

/-!
# Leaf Guard Refutations for `Trusted.MirSemantics.SliceContracts`

Direct-call negative refutations decoupled from `Boundary.lean` and
`GuardRefuteBase.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-! ## `swap` -/

/-- `a.swap(i, j)` on the first two elements of allocation `1`. -/
noncomputable def srSwap (m : MemoryState) (i j : Nat) : CoreCallOutcome :=
  execSliceOpOutcome m (.swap ssU8Ty)
    [(.ref .mut (.slice ssU8Ty), .slicePtr (ssPtr 1) 2), ssUsize i, ssUsize j]
    .unit

/-- Guard `slice_swap_first_bound`: `a.swap(2, 0)` on two elements panics,
although the allocation has a third byte. -/
theorem refute_slice_swap_first_bound : srSwap ssMem 2 0 = .panicked :=
  rfl

/-- Guard `slice_swap_second_bound`: so does `a.swap(0, 2)`. -/
theorem refute_slice_swap_second_bound : srSwap ssMem 0 2 = .panicked :=
  rfl

/-- Guard `slice_swap_valid`: `a.swap(0, 0)` needs a valid slice, here one
whose second element is uninitialized. -/
theorem refute_slice_swap_valid :
    srSwap { nextAllocId := 2, allocations := [ssBuf 1 [ssB 2, .uninit]] }
      0 0 = .fault .undefined :=
  rfl

/-- Guard `slice_swap_exchanges`: each element ends up at the index of the
other one. -/
theorem refute_slice_swap_exchanges :
    ssAfter (srSwap ssMem 0 1) = some (.ok [ssU8 5, ssU8 2, ssU8 9]) :=
  rfl

/-- Guard `slice_swap_elem_type`: `.swap elem` refuses a slice of another
element type. -/
theorem refute_slice_swap_elem_type :
    execSliceOpOutcome ssMem (.swap ssU8Ty)
      [(.ref .mut (.slice (.int .i8 true)), .slicePtr (ssPtr 1) 2), ssUsize 0,
        ssUsize 1] .unit = .fault .unsupported :=
  rfl

/-! ## `reverse` -/

/-- Guard `slice_reverse_valid`: a null slice is `.undefined`, even when it is
empty. -/
theorem refute_slice_reverse_valid :
    evalSliceReverse ssMem ssU8Ty ⟨none, 0, .isize⟩ 0 = .error .undefined :=
  rfl

/-- Guard `slice_reverse_typed_copies`: the swapped elements lose their padding,
here the second byte of each. -/
theorem refute_slice_reverse_typed_copies :
    (match evalSliceReverse
        { nextAllocId := 2,
          allocations := [ssBuf 1 [ssB 1, ssB 2, ssB 3, ssB 4]] }
        (.struct_ ⟨5, 2, 0, [0]⟩ [ssU8Ty]) (ssPtr 1) 2 with
     | .ok m => some (m.allocations.map (·.bytes))
     | .error _ => none) = some [[ssB 3, .uninit, ssB 1, .uninit]] :=
  rfl

/-- Guard `slice_reverse_swaps_ends`: the first and the last element trade
places. The middle one and an element past the slice stay. -/
theorem refute_slice_reverse_swaps_ends :
    ssAfter (execSliceOpOutcome ssMem (.reverse ssU8Ty)
        [(.ref .mut (.slice ssU8Ty), .slicePtr (ssPtr 1) 3)] .unit) =
        some (.ok [ssU8 9, ssU8 5, ssU8 2]) ∧
      ssAfter (execSliceOpOutcome ssMem (.reverse ssU8Ty)
        [(.ref .mut (.slice ssU8Ty), .slicePtr (ssPtr 1) 2)] .unit) =
        some (.ok [ssU8 5, ssU8 2, ssU8 9]) :=
  ⟨rfl, rfl⟩

/-- Guard `slice_reverse_moves_inward`: after the ends, the elements next to
them trade places. -/
theorem refute_slice_reverse_moves_inward :
    (match evalSliceReverse
        { nextAllocId := 2,
          allocations := [ssBuf 1 [ssB 1, ssB 2, ssB 3, ssB 4, ssB 5]] }
        ssU8Ty (ssPtr 1) 5 with
     | .ok m => some (m.allocations.map (·.bytes))
     | .error _ => none) = some [[ssB 5, ssB 4, ssB 3, ssB 2, ssB 1]] :=
  rfl

/-- Guard `slice_reverse_elem_type`: `.reverse elem` refuses a slice of another
element type. -/
theorem refute_slice_reverse_elem_type :
    execSliceOpOutcome ssMem (.reverse ssU8Ty)
      [(.ref .mut (.slice (.int .i8 true)), .slicePtr (ssPtr 1) 2)] .unit =
      .fault .unsupported :=
  rfl

/-! ## `binary_search` -/

/-- `s.binary_search(&1)` for the first `len` elements of allocation `1`. -/
noncomputable def srSearch (m : MemoryState) (len : UInt64) :
    Except FaultKind (Bool × Nat) :=
  evalSliceBinarySearch m .i8 false (ssPtr 1) len (ssPtr 2)

/-- Guard `slice_binary_search_empty`: searching an empty slice compares no
element. -/
theorem refute_slice_binary_search_empty :
    srSearch ssMem 0 = .ok (false, 0) :=
  rfl

/-- Guard `slice_binary_search_valid`: a null slice is `.undefined`, even when
it is empty. -/
theorem refute_slice_binary_search_valid :
    evalSliceBinarySearch ssMem .i8 false ⟨none, 0, .isize⟩ 0 (ssPtr 2) =
      .error .undefined :=
  rfl

/-- Guard `slice_binary_search_oob`: comparing an element past the end is
`.undefined`. -/
theorem refute_slice_binary_search_oob :
    searchCmpV2 [ssU8 2] (ssU8 5) 1 = .error .undefined :=
  rfl

/-- Guard `slice_binary_search_fuel`: a search that runs out of steps with
elements left is `.unsupported`. -/
theorem refute_slice_binary_search_fuel :
    searchLoopV2 [ssU8 2, ssU8 5] (ssU8 5) 0 2 0 = .error .unsupported :=
  rfl

/-- Guard `slice_binary_search_upper_half`: the search moves to the upper half
unless the middle element is greater. -/
theorem refute_slice_binary_search_upper_half :
    searchLoopV2 [ssU8 2, ssU8 5, ssU8 9] (ssU8 5) 3 3 0 = .ok 1 :=
  rfl

/-- Guard `slice_binary_search_insert_index`: when the last compared element is
less, the insertion index is the one after it. -/
theorem refute_slice_binary_search_insert_index :
    evalSliceBinarySearch
      { nextAllocId := 3,
        allocations := [ssBuf 1 [ssB 2, ssB 4], ssBuf 2 [ssB 5]] }
      .i8 false (ssPtr 1) 2 (ssPtr 2) = .ok (false, 2) :=
  rfl

/-- Guard `slice_binary_search_elem_type`: `.binarySearch` refuses a slice of
another integer type. -/
theorem refute_slice_binary_search_elem_type :
    execSliceOpOutcome ssMem (.binarySearch .i8 false)
      [(.ref .shared (.slice (.int .i8 true)), .slicePtr (ssPtr 1) 3),
        (.ref .shared ssU8Ty, .ptr (ssPtr 2))] ssSearchTy =
      .fault .unsupported :=
  rfl

/-- Guard `slice_binary_search_value_type`: `.binarySearch` refuses a reference
to a value of another type. -/
theorem refute_slice_binary_search_value_type :
    execSliceOpOutcome ssMem (.binarySearch .i8 false)
      [(.ref .shared (.slice ssU8Ty), .slicePtr (ssPtr 1) 3),
        (.ref .shared (.int .i8 true), .ptr (ssPtr 2))] ssSearchTy =
      .fault .unsupported :=
  rfl

/-- Guard `slice_binary_search_dest_shape`: the result is written only as a
`Result<usize, usize>`. -/
theorem refute_slice_binary_search_dest_shape :
    execSliceOpOutcome ssMem (.binarySearch .i8 false)
      [(.ref .shared (.slice ssU8Ty), .slicePtr (ssPtr 1) 3),
        (.ref .shared ssU8Ty, .ptr (ssPtr 2))]
      (.adtEnum ⟨8, 16, 3, .isize, true, [0, 1], 0, .i64, false, 0, 1, .direct⟩
        [.struct_ ⟨81, 16, 3, [8]⟩ [.int .isize false],
         .struct_ ⟨82, 16, 3, [8]⟩ [ssU8Ty]]) = .fault .unsupported :=
  rfl

end GuardMutation
