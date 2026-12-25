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
import Trusted.MirSemantics.StructuralContracts
import StructuralContractsSanity

/-!
# Leaf Guard Refutations for `Trusted.MirSemantics.StructuralContracts`

Direct-call negative refutations decoupled from `Boundary.lean` and
`GuardRefuteBase.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Guard `structural_read_buf_provenance`: reading an element through a
pointer without provenance is `.undefined`. -/
theorem refute_structural_read_buf_provenance :
    readBufBytesV2 MemoryState.empty scU8Lay scDangling 0 1 =
      .error .undefined :=
  rfl

/-- Guard `structural_write_buf_provenance`: writing an element through a
pointer without provenance is `.undefined`. -/
theorem refute_structural_write_buf_provenance :
    writeBufBytesV2 MemoryState.empty scU8Lay scDangling 0 [scB 1] =
      .error .undefined :=
  rfl

/-- Guard `structural_exact_vec_zero_bytes_cap`: a `Vec<()>` of `2^63` elements
that allocates nothing records capacity `0`, not `2^63`, which is the `None`
niche of `Option<Vec<()>>`. -/
theorem refute_structural_exact_vec_zero_bytes_cap :
    exactVecV2 ⟨0, 0⟩ scDangling (Nat.pow 2 63) =
      .vec scDangling 0 (UInt64.ofNat (Nat.pow 2 63)) :=
  rfl

/-- `Vec<Vec<u8>>` in allocation `1`, whose buffer (allocation `2`) holds one
handle that owns the byte `7` in allocation `3`. -/
noncomputable def srNestedMem : MemoryState :=
  scMem [scVecHandle 1 2 1 1, scVecHandle 2 3 1 1, scBuf 3 [scB 7]]

/-- The buffer that the inner `Vec` of a clone of `srNestedMem` owns. -/
noncomputable def srNestedClone (copies : Bool) : Option AllocId :=
  match evalStructuralClone srNestedMem (.vec scVecU8Ty) copies (scPtr 1) with
  | .ok (.vec p _ _, m) =>
    match loadIndirectV2 m scVecU8Ty ⟨p.allocId.getD 0, 0⟩ with
    | .ok (some (.vec q _ _)) => some (Option.getD q.allocId 0)
    | _ => none
  | _ => none

/-- Guard `structural_bytewise_ty`: cloning a `Vec<Vec<u8>>` clones the inner
`Vec`s, so the copy does not own the buffer of the original (allocation `3`).
Copying the bytes of the inner handle would leave two owners. -/
theorem refute_structural_bytewise_ty : srNestedClone false = some 5 := rfl

/-- Guard `structural_copies_no_owner`: so it does if the library copies the
bytes of the elements that own no heap memory. -/
theorem refute_structural_copies_no_owner : srNestedClone true = some 5 := rfl

/-- The buffer of a clone of the `Vec<S>` in allocation `1`, for
`#[repr(C)] struct S(u8, u16)`. The second byte of an `S` is padding, and here
it has a value. -/
noncomputable def srPaddedClone (copies : Bool) : Option (List AllocByte) :=
  let m := scMem [scVecHandle 1 2 1 1,
    { scBuf 2 [scB 7, scB 8, scB 9, scB 0] with alignLog2 := 1 }]
  let elem := .struct_ ⟨1, 4, 1, [0, 2]⟩ [scU8Ty, .int .i16 false]
  match evalStructuralClone m (.vec elem) copies (scPtr 1) with
  | .ok (_, m1) => scBytes m1 4 4
  | .error _ => none

/-- Guard `structural_copies_padding`: the padding is copied if the library
copies the bytes of the elements. -/
theorem refute_structural_copies_padding :
    srPaddedClone true = some [scB 7, scB 8, scB 9, scB 0] :=
  rfl

/-- Guard `structural_drops_padding`: the padding has no value in elements that
the library clones one by one. -/
theorem refute_structural_drops_padding :
    srPaddedClone false = some [scB 7, .uninit, scB 9, scB 0] :=
  rfl

/-- Guard `structural_clone_array_len`: a value that has fewer elements than
its array type is refused. -/
theorem refute_structural_clone_array_len :
    cloneValV2 true MemoryState.empty (.array scU8Ty 2) (.array [scU8 1]) =
      .error .unsupported :=
  rfl

/-- Guard `structural_clone_fallback_data`: a type outside the structural
model, here the unsized `[u8]`, is refused instead of copied. -/
theorem refute_structural_clone_fallback_data :
    cloneValV2 true MemoryState.empty (.slice scU8Ty) .unit =
      .error .unsupported :=
  rfl

/-- Guard `structural_clone_variant_index`: a variant index past the last
variant is refused. -/
theorem refute_structural_clone_variant_index :
    cloneNthV2 true MemoryState.empty [.unit] 1 .unit = .error .unsupported :=
  rfl

/-- Guard `structural_clone_field_count`: a value with fewer fields than its
struct type is refused. -/
theorem refute_structural_clone_field_count :
    cloneFieldsV2 true MemoryState.empty [scU8Ty] [] = .error .unsupported :=
  rfl

/-- Guard `structural_read_owned_ref_type`: only owned data is read through
`&T`, so `&&u8` is refused, although allocation `1` holds a valid `&u8`. -/
theorem refute_structural_read_owned_ref_type :
    readOwnedRefV2
        (scMem [
          { allocId := 1, alignLog2 := 3, mutability := .shared, live := true,
            bytes := List.replicate 8 (.init 0 (some 2)) },
          scBuf 2 [scB 7]])
        (.ref .shared scU8Ty) (scPtr 1) = .error .unsupported :=
  rfl

/-- Guard `structural_read_owned_ref_valid`: `&Vec<u8>` whose buffer is dead is
`.undefined`, even though the bytes of the handle decode. -/
theorem refute_structural_read_owned_ref_valid :
    readOwnedRefV2
        (scMem [scVecHandle 1 2 1 1, { scBuf 2 [scB 7] with live := false }])
        scVecU8Ty (scPtr 1) = .error .undefined :=
  rfl

/-- Guard `structural_clone_arg_type`: `.clone ty` refuses an argument that
refers to another type. -/
theorem refute_structural_clone_arg_type :
    execStructuralOpOutcome (scMem [scBuf 2 [scB 7]]) (.clone scU8Ty true)
        [(.ref .shared .bool, .ptr (scPtr 2))] scU8Ty = .fault .unsupported :=
  rfl

/-- Guard `structural_clone_dest_type`: `.clone ty` refuses a destination of
another type. -/
theorem refute_structural_clone_dest_type :
    execStructuralOpOutcome (scMem [scBuf 2 [scB 7]]) (.clone scU8Ty true)
        [(.ref .shared scU8Ty, .ptr (scPtr 2))] .bool = .fault .unsupported :=
  rfl

end GuardMutation
