-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Trusted.MirSemantics.Enum

/-!
# Guard Refutations for Raw Pointers to Slices with Heap Buffers

`tyHasHandleSlicePtrV2` (`Trusted.MirSemantics.Enum`) has to find such a pointer
in every type of a local that may hold one.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

attribute [instance] lp64Layout

/-- `*const [Vec<u8>]`. -/
noncomputable def handleSlicePtrTy : MirTy :=
  .rawPtr .shared (.slice (.vec (.int .i8 false)))

/-- Guard `enum_v2_handle_slice_ptr_option`: a local may have the type
`Option<*const [Vec<u8>]>`, and `tyHasHandleSlicePtrV2` finds the pointer. -/
theorem refute_enum_v2_handle_slice_ptr_option :
    isSupportedV2LocalTy (.option handleSlicePtrTy) = true ∧
      tyHasHandleSlicePtrV2 (.option handleSlicePtrTy) = true :=
  ⟨rfl, rfl⟩

/-- Guard `enum_v2_handle_slice_ptr_cell`: the same for an `UnsafeCell`. -/
theorem refute_enum_v2_handle_slice_ptr_cell :
    isSupportedV2LocalTy (.unsafeCell handleSlicePtrTy) = true ∧
      tyHasHandleSlicePtrV2 (.unsafeCell handleSlicePtrTy) = true :=
  ⟨rfl, rfl⟩

end GuardMutation
