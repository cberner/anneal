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

/-- `#[repr(C)] struct S(u8, u16)`, whose second byte is padding. -/
noncomputable def srPaddedTy : MirTy :=
  .struct_ ⟨1, 4, 1, [0, 2]⟩ [scU8Ty, .int .i16 false]

/-- The bytes of the buffer `aid` in a clone of `v : ty`. Before the clone,
allocation `1` is a `Vec<S>` that owns allocation `2`, whose padding has a
value. -/
noncomputable def srPaddedClone (copies : Bool)
    (aid : AllocId) (ty : MirTy) (v : Val) : Option (List AllocByte) :=
  let m := scMem [scVecHandle 1 2 1 1,
    { scBuf 2 [scB 7, scB 8, scB 9, scB 0] with alignLog2 := 1 }]
  match cloneValV2 copies m ty v with
  | .ok (_, m1) => scBytes m1 aid 4
  | .error _ => none

/-- Guard `structural_copies_padding`: the padding is copied if the library
copies the bytes of the elements. -/
theorem refute_structural_copies_padding :
    srPaddedClone true 4 (.vec srPaddedTy) (.vec (scPtr 2) 1 1) =
      some [scB 7, scB 8, scB 9, scB 0] :=
  rfl

/-- Guard `structural_drops_padding`: the padding has no value in elements that
the library clones one by one. -/
theorem refute_structural_drops_padding :
    srPaddedClone false 4 (.vec srPaddedTy) (.vec (scPtr 2) 1 1) =
      some [scB 7, .uninit, scB 9, scB 0] :=
  rfl

/-- Guards `structural_boxed_slice_padding`, `structural_box_padding`,
`structural_nested_padding`, and `structural_field_padding`: the same holds in
a boxed slice, in a `Box`, in a `Vec` that is an element of a buffer of each
kind (the clone of its buffer is allocation `5`), and in a `Vec` that is a part
of a value. -/
theorem refute_structural_padding_everywhere :
    let cloned := srPaddedClone false
    let sTy := srPaddedTy
    let vecTy := .vec sTy
    let vec := .vec (scPtr 2) 1 1
    let enumLay := ⟨3, 24, 3, .isize, true, [0], 0, .i64, false, 0, 0, .direct⟩
    [ cloned 4 (.box (.slice sTy)) (.boxPtr (scPtr 2) (some 1)),
      cloned 4 (.box sTy) (.boxPtr (scPtr 2) none),
      cloned 5 (.vec vecTy) (.vec (scPtr 1) 1 1),
      cloned 5 (.box (.slice vecTy)) (.boxPtr (scPtr 1) (some 1)),
      cloned 5 (.box vecTy) (.boxPtr (scPtr 1) none),
      cloned 4 (.tuple [vecTy]) (.tuple [vec]),
      cloned 4 (.struct_ ⟨2, 24, 3, [0]⟩ [vecTy]) (.tuple [vec]),
      cloned 4 (.option vecTy) (.optionVal (some vec)),
      cloned 4 (.adtEnum enumLay [vecTy]) (.adtVal 0 vec),
      cloned 4 (.array vecTy 1) (.array [vec]) ] =
      List.replicate 10 (some [scB 7, .uninit, scB 9, scB 0]) :=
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

/-! ## Comparisons -/

/-- Guard `structural_cmp_prefix`: a proper prefix is less than the longer
sequence, so the two are not equal. -/
theorem refute_structural_cmp_prefix :
    cmpValsV2 (structCmpV2 MemoryState.empty scU8Ty) [scU8 1] [scU8 1, scU8 2] =
      .ok .less :=
  rfl

/-- The slices `[256]` and `[255]` of `u16` in allocations `1` and `2`, as
`powerpc` stores them. -/
noncomputable def srPowerpcMem : MemoryState :=
  scMem [{ scBuf 1 [scB 1, scB 0] with alignLog2 := 1 },
    { scBuf 2 [scB 0, scB 255] with alignLog2 := 1 }]

/-- Guard `structural_cmp_first_difference`: the first difference decides, so
`[2, 1]` is greater than `[1, 2]`. On a big-endian target, `256` is greater than
`255`. -/
theorem refute_structural_cmp_first_difference :
    cmpValsV2 (structCmpV2 MemoryState.empty scU8Ty) [scU8 2, scU8 1]
        [scU8 1, scU8 2] = .ok .greater ∧
      @execStructuralOpOutcome bigEndian arm32Layout srPowerpcMem
        (.cmp (.slice (.int .i16 false)))
        [(.ref .shared (.slice (.int .i16 false)), .slicePtr (scPtr 1) 1),
          (.ref .shared (.slice (.int .i16 false)), .slicePtr (scPtr 2) 1)]
        .ordering = .ok (.ordering .greater) srPowerpcMem :=
  ⟨rfl, rfl⟩

/-- `Result<u8, bool>` whose variants have the discriminants `1` and `0`. -/
noncomputable def srEnumTy : MirTy :=
  .adtEnum ⟨7, 2, 0, .isize, true, [1, 0], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨71, 2, 0, [1]⟩ [scU8Ty], .struct_ ⟨72, 2, 0, [1]⟩ [.bool]]

/-- Guard `structural_cmp_discriminants`: variants compare by discriminant, not
by index, and before their fields. -/
theorem refute_structural_cmp_discriminants :
    structCmpV2 MemoryState.empty srEnumTy (.adtVal 0 (.tuple [scU8 0]))
      (.adtVal 1 (.tuple [.bool true])) = .ok .greater :=
  rfl

/-- Guard `structural_cmp_variant_range`: a variant without a discriminant is
refused, not equal to itself. -/
theorem refute_structural_cmp_variant_range :
    cmpVariantsV2 .i8 false [0] 1 1 = .error .unsupported :=
  rfl

/-- Guard `structural_cmp_fields`: every field takes part in the comparison. -/
theorem refute_structural_cmp_fields :
    structCmpV2 MemoryState.empty (.tuple [scU8Ty, .bool])
      (.tuple [scU8 1, .bool true]) (.tuple [scU8 1, .bool false]) =
      .ok .greater :=
  rfl

/-- Guard `structural_cmp_option_none`: `None` is less than `Some(0)`. -/
theorem refute_structural_cmp_option_none :
    structCmpV2 MemoryState.empty (.option scU8Ty) (.optionVal none)
      (.optionVal (some (scU8 0))) = .ok .less :=
  rfl

/-- Guard `structural_cmp_bool_order`: `false` is less than `true`. -/
theorem refute_structural_cmp_bool_order :
    structCmpV2 MemoryState.empty .bool (.bool false) (.bool true) =
      .ok .less :=
  rfl

/-- Guard `structural_cmp_payload`: two values of the same variant compare by
their fields. -/
theorem refute_structural_cmp_payload :
    structCmpV2 MemoryState.empty srEnumTy (.adtVal 0 (.tuple [scU8 1]))
      (.adtVal 0 (.tuple [scU8 2])) = .ok .less :=
  rfl

/-- What `op` returns for the `Vec<u8>` in allocation `1` and itself at a
destination of type `dst`. -/
noncomputable def srCompareTo (op : StructuralOp) (dst : MirTy) :
    CoreCallOutcome :=
  let arg : MirTy × Val := (.ref .shared scVecU8Ty, .ptr (scPtr 1))
  execStructuralOpOutcome scVecMem op [arg, arg] dst

/-- Guard `structural_eq_dest_type`: `==` returns only a `bool`. -/
theorem refute_structural_eq_dest_type :
    srCompareTo (.eq scVecU8Ty false) scU8Ty = .fault .unsupported :=
  rfl

/-- Guard `structural_cmp_dest_type`: `cmp` returns only an `Ordering`. -/
theorem refute_structural_cmp_dest_type :
    srCompareTo (.cmp scVecU8Ty) .bool = .fault .unsupported :=
  rfl

/-- Guard `structural_cmp_unsupported`: values of a type outside the structural
model, here two references, are not compared. -/
theorem refute_structural_cmp_unsupported :
    structCmpV2 MemoryState.empty (.ref .shared scU8Ty) (.ptr (scPtr 1))
      (.ptr (scPtr 1)) = .error .unsupported :=
  rfl

/-- Guard `structural_cmp_arg_type`: `.eq ty` refuses an argument that refers
to another type. -/
theorem refute_structural_cmp_arg_type :
    readCmpArgV2 (scMem [scBuf 2 [scB 7]]) scU8Ty
      (.ref .shared (.int .i8 true), .ptr (scPtr 2)) =
      .error .unsupported :=
  rfl

/-- `&u8` in allocation `1` to the byte `7` in allocation `2`. -/
noncomputable def srRefMem : MemoryState :=
  scMem [{ allocId := 1, alignLog2 := 3, mutability := .shared, live := true,
           bytes := List.replicate 8 (.init 0 (some 2)) }, scBuf 2 [scB 7]]

/-- Guard `structural_cmp_outer_ref_type`: neither does `.eq u8` read an
argument of type `&&i8`. -/
theorem refute_structural_cmp_outer_ref_type :
    readCmpArgV2 srRefMem scU8Ty
        (.ref .shared (.ref .shared (.int .i8 true)), .ptr (scPtr 1)) =
        .error .unsupported ∧
      readCmpArgV2 srRefMem scU8Ty
        (.ref .shared (.ref .shared scU8Ty), .ptr (scPtr 1)) = .ok (scU8 7) :=
  ⟨rfl, rfl⟩

/-- Guard `structural_cmp_slice_valid`: comparing through a null `&[u8]` is
`.undefined`, even when it is empty. -/
theorem refute_structural_cmp_slice_valid :
    readCmpArgV2 MemoryState.empty (.slice scU8Ty)
      (.ref .shared (.slice scU8Ty), .slicePtr ⟨none, 0, .isize⟩ 0) =
      .error .undefined :=
  rfl

/-- Guard `structural_ne_negates`: `v != v` is false. -/
theorem refute_structural_ne_negates :
    execStructuralOpOutcome scVecMem (.eq scVecU8Ty true)
      [(.ref .shared scVecU8Ty, .ptr (scPtr 1)),
        (.ref .shared scVecU8Ty, .ptr (scPtr 1))] .bool =
      .ok (.bool false) scVecMem :=
  rfl

end GuardMutation
