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
import Trusted.MirSemantics.SliceSort

/-!
# Leaf Positive Sanity Check for `Trusted.MirSemantics.SliceSort`

Holds shared helpers and positive canaries for `SliceSortRefutations.lean`,
importing only `Trusted.MirSemantics.SliceSort` (no `Step` or `Boundary`
dependency).
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

attribute [instance] littleEndian
attribute [instance] lp64Layout

noncomputable def sortU8 : MirTy := .int .i8 false
noncomputable def sortI8 : MirTy := .int .i8 true

/-- Initialized bytes without provenance. -/
noncomputable def sortBytes (l : List UInt8) : List AllocByte :=
  l.map (fun b => .init b none)

/-- A memory whose allocation 1 holds `bytes`. -/
noncomputable def sortMemory (bytes : List AllocByte) : MemoryState :=
  { nextAllocId := 2, allocations := [
      { allocId := 1, alignLog2 := 1, mutability := .mut, bytes := bytes
        live := true }] }

/-- A `&mut [elem]` to the first `len` elements of allocation 1. -/
noncomputable def sortSlice (elem : MirTy) (len : UInt64) :
    List (MirTy × Val) :=
  [(.ref .mut (.slice elem), .slicePtr ⟨some 1, 0, .isize⟩ len)]

/-- Unsigned and signed keys order the elements in front of the length. -/
theorem sanity_slice_sort :
    execSliceSortByKey (sortMemory (sortBytes [3, 1, 255, 0])) []
        (sortSlice sortU8 3) .unit =
      .ok .unit (sortMemory (sortBytes [1, 3, 255, 0])) ∧
    execSliceSortByKey (sortMemory (sortBytes [3, 1, 255, 0])) []
        (sortSlice sortI8 3) .unit =
      .ok .unit (sortMemory (sortBytes [255, 1, 3, 0])) :=
  ⟨rfl, rfl⟩

end GuardMutation
