-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Trusted.MirSemantics.Boundary

/-!
# Guard Refutations for Raw Pointers in Concurrent Programs

The conditions on casts of raw pointers that `Trusted.MirSemantics.Boundary` has
for the bodies of a concurrent program.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

attribute [instance] lp64Layout

noncomputable def u8Ty : MirTy := .int .i8 false
noncomputable def u32Ty : MirTy := .int .i32 false

/-- A body that makes its result of type `dst`, a raw pointer, from an argument
of type `src` and a `usize`. -/
noncomputable def rawPtrExtentBody (src dst : MirTy)
    (stmts : List StatementKind) (term : TerminatorKind) : Body := {
  argumentCount := 2
  locals := [dst, src, .int .isize false]
  basicBlocks := [{ statements := stmts, terminator := term },
    { statements := [], terminator := .return_ }]
  identity := "guard_mutation::raw_ptr_extent"
}

/-- `_0 = <*mut _>::cast(copy _1) -> bb1`. -/
noncomputable def rawPtrCastCall : TerminatorKind :=
  .coreCall (.ptrCast .mut) [.copy ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_

noncomputable def rawU8Ty : MirTy := .rawPtr .mut u8Ty
noncomputable def rawU32Ty : MirTy := .rawPtr .mut u32Ty
noncomputable def rawU8SliceTy : MirTy := .rawPtr .mut (.slice u8Ty)

/-- Anti-overreach canary: a cast may keep the pointee, also an unsized one, or
take a smaller one. -/
theorem positive_boundary_v2_raw_ptr_extent :
    rawPtrsKeepExtentV2
      (rawPtrExtentBody rawU32Ty rawU32Ty [] rawPtrCastCall) = true ∧
    rawPtrsKeepExtentV2
      (rawPtrExtentBody rawU32Ty rawU8Ty [] rawPtrCastCall) = true ∧
    rawPtrsKeepExtentV2
      (rawPtrExtentBody rawU8SliceTy rawU8SliceTy [] rawPtrCastCall) = true :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `boundary_v2_raw_ptr_extent_size`: a `*mut u32` reaches further than
the `*mut u8` that it is made from. -/
theorem refute_boundary_v2_raw_ptr_extent_size :
    rawPtrExtentKeptV2 (some rawU8Ty) (some rawU32Ty) = false :=
  rfl

/-- Guard `boundary_v2_raw_ptr_extent_unsized`: a slice may be empty, so a
pointer to one says nothing about the reach of a pointer to an element. -/
theorem refute_boundary_v2_raw_ptr_extent_unsized :
    rawPtrExtentKeptV2 (some rawU8SliceTy) (some rawU8Ty) = false :=
  rfl

/-- Guard `boundary_v2_raw_ptr_extent_cast`: `<*mut u8>::cast::<u32>`. -/
theorem refute_boundary_v2_raw_ptr_extent_cast :
    rawPtrsKeepExtentV2
      (rawPtrExtentBody rawU8Ty rawU32Ty [] rawPtrCastCall) = false :=
  rfl

/-- Guard `boundary_v2_raw_ptr_extent_transmute`:
`mem::transmute::<*mut u8, *mut u32>`. -/
theorem refute_boundary_v2_raw_ptr_extent_transmute :
    rawPtrsKeepExtentV2 (rawPtrExtentBody rawU8Ty rawU32Ty
      [.assign ⟨0, []⟩ (.cast .transmute (.copy ⟨1, []⟩) rawU32Ty)]
      (.goto 1)) = false :=
  rfl

/-- Guard `boundary_v2_raw_ptr_extent_raw_slice`:
`ptr::slice_from_raw_parts_mut` with a length known only at run time. -/
theorem refute_boundary_v2_raw_ptr_extent_raw_slice :
    rawPtrsKeepExtentV2 (rawPtrExtentBody rawU8Ty rawU8SliceTy []
      (.coreCall (.ptrSliceFromRawParts .mut u8Ty)
        [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_)) = false :=
  rfl

/-- Guard `boundary_v2_raw_ptr_extent_slice_as_ptr`: `<[u8]>::as_ptr` points to
a whole `u8`, even if the slice is empty. -/
theorem refute_boundary_v2_raw_ptr_extent_slice_as_ptr :
    rawPtrsKeepExtentV2 (rawPtrExtentBody (.ref .shared (.slice u8Ty))
      (.rawPtr .shared u8Ty) [] (.coreCall (.sliceAsPtr u8Ty)
        [.copy ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_)) = false :=
  rfl

/-- Guard `boundary_v2_raw_ptr_extent_slice_as_mut_ptr`: so does
`<[u8]>::as_mut_ptr`. -/
theorem refute_boundary_v2_raw_ptr_extent_slice_as_mut_ptr :
    rawPtrsKeepExtentV2 (rawPtrExtentBody (.ref .mut (.slice u8Ty)) rawU8Ty []
      (.coreCall (.sliceAsMutPtr u8Ty) [.move ⟨1, []⟩] ⟨0, []⟩ (some 1)
        .continue_)) = false :=
  rfl

/-- Guard `boundary_v2_raw_ptr_extent_aggregate`: the aggregate that
`ptr::slice_from_raw_parts_mut` is made of. -/
theorem refute_boundary_v2_raw_ptr_extent_aggregate :
    rawPtrsKeepExtentV2 (rawPtrExtentBody rawU8Ty rawU8SliceTy
      [.assign ⟨0, []⟩ (.aggregateRawPtr (.slice u8Ty) .mut (.copy ⟨1, []⟩)
        (.copy ⟨2, []⟩))] (.goto 1)) = false :=
  rfl

end GuardMutation
