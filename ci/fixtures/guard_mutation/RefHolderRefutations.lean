-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import GuardRefuteWf

/-!
# Negative Refutations for References to Places That Hold References

Exercises the guards of `ci/guard_mutation/mir_ref_holders.toml`: which types
are places that hold references, the validity, footprint, and niche layout of
the references stored there, the signatures that may mention them, and the
check that a call leaves its caller no pointer that the caller cannot use.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- `struct Holder<'a>(&'a bool)`. -/
private noncomputable def rhHolder : MirTy :=
  .struct_ ⟨1, 8, 3, [0]⟩ [.ref .shared .bool]

/-- The private state of a slice iterator over `u8`. -/
private noncomputable def rhCursor : MirTy :=
  .struct_ ⟨4294967296 + 2, 16, 3, [0]⟩
    [.ref .shared (.slice (.int .i8 false))]

/-- `struct Mixed<'a>(&'a bool, Vec<bool>)`. -/
private noncomputable def rhMixed : MirTy :=
  .struct_ ⟨3, 32, 3, [0, 8]⟩ [.ref .shared .bool, .vec .bool]

/-- `struct Two<'a>(&'a bool, &'a bool)`. -/
private noncomputable def rhTwo : MirTy :=
  .struct_ ⟨4, 16, 3, [0, 8]⟩ [.ref .shared .bool, .ref .shared .bool]

/-- `struct Boxed<'a>(&'a Box<u64>)`. -/
private noncomputable def rhBoxed : MirTy :=
  .struct_ ⟨5, 8, 3, [0]⟩ [.ref .shared (.box (.int .i64 false))]

/-- `struct Callback<'a>(fn(), &'a bool)`. -/
private noncomputable def rhCallback : MirTy :=
  .struct_ ⟨18, 16, 3, [0, 8]⟩ [.fnPtr 0, .ref .shared .bool]

/-- `Cow<'_, [u8]>`, or `Bound<&[u8]>`. -/
private noncomputable def rhKeyEnum (isCow : Bool) : MirTy :=
  let bytes : MirTy := .ref .shared (.slice (.int .i8 false))
  let layout (discriminants : List Nat) : AdtEnumLayout :=
    ⟨14, 24, 3, .isize, true, discriminants, 0, .isize, false, 0, 0, .single⟩
  if isCow then
    .adtEnum (layout [0, 1])
      [.struct_ ⟨15, 24, 3, [0]⟩ [bytes],
        .struct_ ⟨16, 24, 3, [0]⟩ [.vec (.int .i8 false)]]
  else
    .adtEnum (layout [0, 1, 2])
      [.struct_ ⟨15, 24, 3, [0]⟩ [bytes], .struct_ ⟨16, 24, 3, [0]⟩ [bytes],
        .struct_ ⟨17, 24, 3, []⟩ []]

/-- `enum Either<T> { A(T), B(u8) }` of 16 bytes. -/
private noncomputable def rhEither (t : MirTy) : MirTy :=
  .adtEnum ⟨10, 16, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨101, 16, 3, [8]⟩ [t],
     .struct_ ⟨102, 16, 3, [1]⟩ [.int .i8 false]]

/-- `Bound<&[u8]>`. -/
private noncomputable def rhKeyBound : MirTy :=
  let key := MirTy.ref .shared (.slice (.int .i8 false))
  .adtEnum ⟨20, 24, 3, .isize, true, [0, 1, 2], 0, .i64, false, 0, 2, .direct⟩
    [.struct_ ⟨201, 24, 3, [8]⟩ [key], .struct_ ⟨202, 24, 3, [8]⟩ [key],
     .struct_ ⟨203, 24, 3, []⟩ []]

/-! ### Types -/

/-- Guards `ref_holders_data_slice_elem`, `ref_holders_data_formatter`,
`ref_holders_data_pointee`, `ref_holders_data_key_bound`,
`ref_holders_data_option_pointee`, `ref_holders_data_iterator_state`,
`ref_holders_data_heap_handle`, `ref_holders_data_owned_enum`, and
`ref_holders_data_bound_enum`: the model follows no reference to a slice of
references, a `Formatter`, or a raw pointer, no `Option<&&T>`, and none next to
a `Vec`. A slice iterator, an enum of owned data, and a `Bound` of a byte key
have checks of their own. -/
theorem refute_ref_data_types :
    isRefHolderTyV2 (.ref .shared (.slice (.ref .shared .bool))) = false ∧
    isRefHolderTyV2 (.ref .mut .fmtFormatter) = false ∧
    isRefHolderTyV2 (.ref .shared (.rawPtr .shared .bool)) = false ∧
    isRefHolderTyV2 (.option (.ref .shared (.ref .shared .bool))) = false ∧
    isRefHolderTyV2 rhCursor = false ∧
    isRefHolderTyV2 rhMixed = false ∧
    isRefHolderTyV2 (rhEither .bool) = false ∧
    isRefHolderTyV2 rhKeyBound = false ∧
    isRefHolderTyV2 (.ref .shared rhKeyBound) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Canary: references, `Option`s of them, and structs and enums of them,
ranges, and plain data hold references that the model follows. So does a struct
with a slice iterator, but plain data holds none. -/
theorem canary_ref_holder_types :
    isRefHolderTyV2 (.ref .shared .bool) = true ∧
    isRefHolderTyV2 (.option (.ref .mut (.slice .bool))) = true ∧
    isRefHolderTyV2 (.ref .mut (.ref .shared rhHolder)) = true ∧
    isRefHolderTyV2 (.struct_ ⟨6, 16, 3, [0, 8]⟩ [rhHolder, .bool]) = true ∧
    isRefHolderTyV2 (.struct_ ⟨6, 24, 3, [0, 8]⟩
      [rhHolder, .range (.int .isize false)]) = true ∧
    isRefHolderTyV2 (.struct_ ⟨6, 24, 3, [0, 16]⟩ [rhCursor, .bool]) = true ∧
    isRefHolderTyV2 (rhEither (.ref .mut .bool)) = true ∧
    isRefHolderTyV2 (.struct_ ⟨6, 24, 3, [0]⟩ [rhKeyBound]) = true ∧
    isRefHolderTyV2 (.struct_ ⟨7, 1, 0, [0]⟩ [.bool]) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `ref_holders_local_mut`, `ref_holders_local_shared`, and
`ref_holders_struct_fields`: a local may refer to a place that holds references,
or be a struct with an `Option<&T>` or a `&&T` in it, only when the model
follows them. -/
theorem refute_ref_holder_locals :
    isSupportedV2LocalTy (.ref .mut (.rawPtr .shared .bool)) = false ∧
    isSupportedV2LocalTy (.ref .shared rhMixed) = false ∧
    isSupportedV2LocalTy (.struct_ ⟨9, 8, 3, [0]⟩
      [.ref .shared (.rawPtr .shared .bool)]) = false ∧
    isSupportedV2LocalTy (.struct_ ⟨9, 16, 3, [0, 8]⟩
      [.ref .shared (.ref .shared .bool), .rawPtr .shared .bool]) = false ∧
    isSupportedV2LocalTy (.ref .mut (.ref .shared .bool)) = true ∧
    isSupportedV2LocalTy (.ref .shared rhHolder) = true ∧
    isSupportedV2LocalTy (.struct_ ⟨9, 16, 3, [0, 8]⟩
      [.ref .shared (.ref .shared .bool), .option (.ref .shared .bool)]) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `ref_holders_leaf_elements` and `ref_holders_leaf_fields`: a place
holds a reference directly, in an element, a buffer, or an `Option`, or in a
field, also when the model does not admit its type. A raw pointer is none. -/
theorem refute_ref_leaf :
    tyHasRefLeafV2 (.option (.ref .shared .bool)) = true ∧
    tyHasRefLeafV2 (.slice (.ref .shared .bool)) = true ∧
    tyHasRefLeafV2 (.vec (.ref .shared .bool)) = true ∧
    tyHasRefLeafV2 rhMixed = true ∧
    tyHasRefLeafV2 (.adtEnum
      ⟨10, 8, 3, .isize, true, [0], 0, .i8, false, 0, 0, .single⟩ [rhHolder]) = true ∧
    tyHasRefLeafV2 (.struct_ ⟨3, 32, 3, [0, 8]⟩
      [.rawPtr .shared .bool, .vec .bool]) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `ref_holders_nested_ref`: the memory behind a reference has to be
walked when a place there holds references, also in a payload enum. The state of
a slice iterator does not count, because its contracts check its slices. -/
theorem refute_nested_ref :
    tyHasNestedHeapHandleV2 (.ref .shared rhHolder) = true ∧
    tyHasNestedHeapHandleV2 (.ref .mut (.option (.ref .shared .bool))) = true ∧
    tyHasNestedHeapHandleV2 (.ref .mut rhCursor) = false ∧
    tyHasNestedHeapHandleV2 (.ref .mut (.adtEnum
      ⟨10, 8, 3, .isize, true, [0], 0, .i8, false, 0, 0, .single⟩ [rhHolder])) =
        true ∧
    tyHasNestedHeapHandleV2 (.ref .mut .bool) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `ref_holders_to_holder_ref`, `ref_holders_to_holder_iterator_state`,
`ref_holders_to_holder_option`, `ref_holders_to_holder_fields`, and
`ref_holders_to_holder_key`: a type holds a reference to a place that holds
references directly, in an `Option`, or in a field. A shared reference to a
`Cow` or `Bound` of a key does not count, but a mutable one does. -/
theorem refute_ref_to_holder :
    tyHasRefToHolderV2 (.ref .shared rhHolder) = true ∧
    tyHasRefToHolderV2 (.ref .mut rhCursor) = true ∧
    tyHasRefToHolderV2 (.option (.ref .shared rhHolder)) = true ∧
    tyHasRefToHolderV2 (.struct_ ⟨8, 8, 3, [0]⟩ [.ref .shared rhHolder]) =
      true ∧
    tyHasRefToHolderV2 rhHolder = false ∧
    tyHasRefToHolderV2 (.ref .shared (rhKeyEnum true)) = false ∧
    tyHasRefToHolderV2 (.ref .shared (rhKeyEnum false)) = false ∧
    tyHasRefToHolderV2 (.ref .mut (rhKeyEnum true)) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `ref_holders_stores_ref`, `ref_holders_stores_shared`,
`ref_holders_stores_iterator_state`, `ref_holders_stores_option`, and
`ref_holders_stores_fields`: a function can store a reference through a `&mut`
to a place that holds one or to a slice iterator, passed directly, behind a
shared reference, in an `Option`, or in a field. It cannot through a shared
reference alone. -/
theorem refute_stores_refs :
    tyStoresRefsV2 (.ref .mut rhHolder) = true ∧
    tyStoresRefsV2 (.ref .mut rhCursor) = true ∧
    tyStoresRefsV2 (.option (.ref .mut rhHolder)) = true ∧
    tyStoresRefsV2 (.struct_ ⟨8, 8, 3, [0]⟩ [.ref .mut rhHolder]) = true ∧
    tyStoresRefsV2 (.ref .shared (.ref .mut rhHolder)) = true ∧
    tyStoresRefsV2 (.ref .shared (.ref .shared rhHolder)) = false ∧
    tyStoresRefsV2 (.ref .mut .bool) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `ref_holders_needs_shared`, `ref_holders_needs_ref`,
`ref_holders_needs_option`, `ref_holders_needs_struct`,
`ref_holders_needs_tuple`, and `ref_holders_needs_enum`: only the sequential
model follows a reference to a holder, wherever a type holds one, a struct field
of type `Option<&T>` or `&&T`, and a `&mut` in an enum. Every model follows a
`&&T` with a flat `T` that is a local, a struct of flat references, also next to
a range, and a shared reference in an enum. -/
theorem refute_needs_ref_holder :
    tyNeedsRefHolderV2 (.ref .shared (.ref .shared (.ref .shared .bool))) =
      true ∧
    tyNeedsRefHolderV2 (.ref .mut (.ref .shared .bool)) = true ∧
    tyNeedsRefHolderV2 (.option (.ref .shared rhHolder)) = true ∧
    tyNeedsRefHolderV2 (.struct_ ⟨8, 8, 3, [0]⟩ [.ref .shared rhHolder]) =
      true ∧
    tyNeedsRefHolderV2 (.struct_ ⟨9, 8, 3, [0]⟩ [.option (.ref .shared .bool)]) =
      true ∧
    tyNeedsRefHolderV2 (.struct_ ⟨9, 8, 3, [0]⟩
      [.ref .shared (.ref .shared .bool)]) = true ∧
    tyNeedsRefHolderV2 (.tuple [.bool, .ref .shared rhHolder]) = true ∧
    tyNeedsRefHolderV2 (rhEither (.ref .mut .bool)) = true ∧
    tyNeedsRefHolderV2 (.ref .shared (.ref .shared .bool)) = false ∧
    tyNeedsRefHolderV2 rhHolder = false ∧
    tyNeedsRefHolderV2 (.struct_ ⟨6, 24, 3, [0, 8]⟩
      [.ref .shared .bool, .range (.int .isize false)]) = false ∧
    tyNeedsRefHolderV2 (.struct_ ⟨7, 1, 0, [0]⟩ [.bool]) = false ∧
    tyNeedsRefHolderV2 (rhEither (.ref .shared .bool)) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private noncomputable def rhUsize : MirTy := .int .isize false
private noncomputable def rhRange : MirTy := .range rhUsize
/-- `struct Pair(bool, bool)`. -/
private noncomputable def rhPair : MirTy :=
  .struct_ ⟨11, 2, 0, [0, 1]⟩ [.bool, .bool]
/-- The state of a slice iterator over `elem`. -/
private noncomputable def rhIter (elem : MirTy) : MirTy :=
  .struct_ ⟨4294967296 + 3, 16, 3, [0]⟩ [.ref .shared (.slice elem)]
/-- As a `Take<Range<usize>>`. -/
private noncomputable def rhTake : MirTy :=
  .struct_ ⟨12, 24, 3, [0, 16]⟩ [rhRange, rhUsize]

/-- Guards `ref_holders_needs_shared_iterator`,
`ref_holders_needs_mut_iterator`, and `ref_holders_needs_receiver`: only the
sequential model has a shared reference to an iterator, or a reference to an
iterator over anything but scalars. Every model has the `&mut` receiver of a
range or of a slice iterator over scalars. By itself, a range is owned data, and
the state of a slice iterator is a struct with a slice. -/
theorem refute_needs_sequential_iterator :
    [.ref .shared rhRange, .ref .shared (.ref .mut rhRange),
      .ref .shared (rhIter .bool), .ref .shared (.ref .mut (rhIter .bool)),
      .ref .mut (rhIter rhPair)].all tyNeedsRefHolderV2 = true ∧
    [rhRange, .ref .mut rhRange, rhTake, .ref .shared rhTake, rhIter .bool,
      .ref .mut (rhIter .bool), rhIter rhPair, .option (.ref .shared rhPair),
      .option (.tuple [rhUsize, .ref .shared rhPair])].any tyNeedsRefHolderV2 =
      false :=
  ⟨rfl, rfl⟩

/-- Guards `ref_holders_only_shared_iterator` and `ref_holders_only_holder`: of
a shared reference to a slice iterator over scalars, every model checks the
place that it points to. Only the sequential model follows the references behind
a `&Holder` or a `&` of another iterator. -/
theorem refute_ref_only_sequential :
    refOnlySequentialV2 (.ref .shared (rhIter .bool)) = false ∧
    refOnlySequentialV2 (.ref .shared (rhIter rhPair)) = true ∧
    refOnlySequentialV2 (.ref .shared rhHolder) = true ∧
    refOnlySequentialV2 (.ref .mut rhHolder) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `ref_holders_iterator_items`: no local is, or refers to, an iterator
over references, because no slice has them. -/
theorem refute_iterator_locals :
    [rhIter (.ref .shared .bool), .ref .mut (rhIter (.ref .shared .bool)),
      .ref .shared (rhIter (.ref .shared .bool))].any isSupportedV2LocalTy =
      false ∧
    [rhIter rhPair, .ref .mut (rhIter rhPair), .ref .shared (rhIter rhPair),
      .ref .shared (rhIter rhRange), rhTake, .ref .mut rhTake,
      .ref .shared (.ref .mut rhRange)].all isSupportedV2LocalTy = true :=
  ⟨rfl, rfl⟩

/-- Guards `ref_holders_option_of_ref`, `ref_holders_option_of_ref_cell`,
`ref_holders_size_option`, `ref_holders_size_array`, `ref_holders_size_field`,
and `ref_holders_size_holder`: only the sequential model has an `Option<&T>` in
memory, or a type whose stored references it follows, so only it gives them, and
the types that hold them, a size. -/
theorem refute_size_only_sequential :
    isOptionOfRefV2 (.option (.ref .shared .bool)) = true ∧
    isOptionOfRefV2 (.unsafeCell (.option (.ref .shared .bool))) = true ∧
    isOptionOfRefV2 (.option (.box .bool)) = false ∧
    sizeOnlySequentialV2 (.option (.ref .shared .bool)) = true ∧
    sizeOnlySequentialV2 (.array (.option (.ref .shared .bool)) 2) = true ∧
    sizeOnlySequentialV2
      (.union_ ⟨11, 8, 3, [0, 0]⟩ [.bool, .option (.ref .shared .bool)]) =
        true ∧
    sizeOnlySequentialV2 (.ref .shared rhHolder) = true ∧
    sizeOnlySequentialV2 (.array (.option .bool) 2) = false ∧
    sizeOnlySequentialV2 rhHolder = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `ref_holders_value_ref`, `ref_holders_value_wrapped`,
`ref_holders_value_struct`, `ref_holders_value_tuple`, and
`ref_holders_value_fields`: only the sequential model finds a value with a
reference to a `Holder` in it valid. Every model has the `Option<&T>` and the
`&&T` in a struct, and checks only the place of a slice iterator over
scalars. -/
theorem refute_value_only_sequential :
    let ref := MirTy.ref .shared rhHolder
    let struct_ := MirTy.struct_ ⟨8, 16, 3, [0, 8]⟩
    valueOnlySequentialV2 ref = true ∧
    valueOnlySequentialV2 (.option ref) = true ∧
    valueOnlySequentialV2 (.array ref 1) = true ∧
    valueOnlySequentialV2 (.unsafeCell ref) = true ∧
    valueOnlySequentialV2 (struct_ [.bool, ref]) = true ∧
    valueOnlySequentialV2 (.tuple [.bool, ref]) = true ∧
    valueOnlySequentialV2 (struct_ [.option (.ref .shared .bool),
      .ref .shared (.ref .shared .bool)]) = false ∧
    valueOnlySequentialV2 (.ref .shared (rhIter .bool)) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `ref_holders_tb_local` and `ref_holders_tb_only_pointee`: Tree
Borrows has a payload enum for an `Option<&T>` field, and its own retags for the
references behind a reference. -/
theorem refute_tb_ref_holders :
    isSupportedV2LocalTy (.struct_ ⟨9, 8, 3, [0]⟩ [.option (.ref .shared .bool)]) =
      true ∧
    isSupportedTbLocalTy (.struct_ ⟨9, 8, 3, [0]⟩ [.option (.ref .shared .bool)]) =
      false ∧
    isTbOnlyPointeeTy .mut (.ref .shared .bool) = true :=
  ⟨rfl, rfl, rfl⟩

/-! ### Signatures -/

/-- An external function that takes one argument of type `t`. -/
private noncomputable def rhStub (t : MirTy) : Body := {
  argumentCount := 1
  locals := [.unit, t]
  basicBlocks := []
  isExternal := true
  identity := "guard_mutation::stub"
}

private noncomputable def rhStubProg (t : MirTy) : Program := {
  scope := .crate
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [rhStub t]
}

/-- Guards `ref_holders_signature_nested` and `ref_holders_signature_holder`: an
external function takes no reference to a place that holds references, by itself
or in a struct, because the assumptions about it do not follow them. -/
theorem refute_stub_nested_ref_signature :
    StubBodyStaticAdmittedV2 (rhStubProg (.ref .shared .bool))
        (rhStub (.ref .shared .bool)) = true ∧
    StubBodyStaticAdmittedV2 (rhStubProg (.ref .shared (.ref .shared .bool)))
        (rhStub (.ref .shared (.ref .shared .bool))) = false ∧
    StubBodyStaticAdmittedV2 (rhStubProg (.ref .shared rhHolder))
        (rhStub (.ref .shared rhHolder)) = false ∧
    StubBodyStaticAdmittedV2
        (rhStubProg (.struct_ ⟨9, 8, 3, [0]⟩ [.ref .shared (.ref .shared .bool)]))
        (rhStub (.struct_ ⟨9, 8, 3, [0]⟩ [.ref .shared (.ref .shared .bool)])) =
      false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### The null niche of `Option<&T>` -/

/-- Guard `ref_holders_option_encode_null`: `Some` of a null reference would
encode like `None`, so it is refused. Any other `Some` has the bytes of the
reference, and `None` of a wide one leaves the length uninitialized. -/
theorem refute_option_ref_encode :
    encodeValV2 profileV2TargetEndian (.option (.ref .shared .bool))
        (.optionVal (some (.ptr ⟨none, 0, .isize⟩))) = .error .unsupported ∧
    encodeValV2 profileV2TargetEndian (.option (.ref .shared (.slice .bool)))
        (.optionVal (some (.slicePtr ⟨none, 0, .isize⟩ 0))) =
      .error .unsupported ∧
    encodeValV2 profileV2TargetEndian (.option (.ref .shared .bool))
        (.optionVal none) = .ok (List.replicate 8 (.init 0 none)) ∧
    encodeValV2 profileV2TargetEndian (.option (.ref .shared .str))
        (.optionVal none) =
      .ok (List.replicate 8 (.init 0 none) ++ List.replicate 8 .uninit) ∧
    encodeValV2 profileV2TargetEndian (.option (.ref .shared .bool))
        (.optionVal (some (.ptr ⟨some 1, 0, .isize⟩))) =
      .ok (List.replicate 8 (.init 0 (some 1))) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `ref_holders_option_decode_null`: zero pointer bytes of which one
carries provenance decode to a null reference, which is neither `None` nor
valid under `Some`. -/
theorem refute_option_ref_decode :
    decodeValV2 profileV2TargetEndian (.option (.ref .shared .bool))
        (.init 0 (some 1) :: List.replicate 7 (.init 0 none)) = .ok none ∧
    decodeValV2 profileV2TargetEndian (.option (.ref .shared .bool))
        (List.replicate 8 (.init 0 none)) = .ok (some (.optionVal none)) ∧
    decodeValV2 profileV2TargetEndian (.option (.ref .shared .bool))
        (List.replicate 8 (.init 0 (some 1))) =
      .ok (some (.optionVal (some (.ptr ⟨some 1, 0, .isize⟩)))) :=
  ⟨rfl, rfl, rfl⟩

/-! ### Validity of the stored references -/

/-- A live `true` in allocation `aid`. -/
private noncomputable def rhBool (aid : AllocId)
    (mutability : Mutability := .mut) : Allocation := {
  allocId := aid, alignLog2 := 0, mutability := mutability
  bytes := [.init 1 none], live := true
}

/-- A live slot in allocation `aid` with a pointer to the start of `target`. -/
private noncomputable def rhSlot (aid target : AllocId)
    (mutability : Mutability := .mut) : Allocation := {
  allocId := aid, alignLog2 := 3, mutability := mutability
  bytes := List.replicate 8 (.init 0 (some target)), live := true
}

/-- As `rhSlot`, with a wide pointer to one element or byte. -/
private noncomputable def rhWideSlot (aid target : AllocId) : Allocation := {
  allocId := aid, alignLog2 := 3, mutability := .mut
  bytes := List.replicate 8 (.init 0 (some target)) ++
    .init 1 none :: List.replicate 7 (.init 0 none)
  live := true
}

/-- Allocations 1 and 2 hold a `bool`, 2 in shared memory. Slot 3 refers to 1,
and 4 is a copy of it in shared memory. Slot 5 dangles. Slots 6, 7, and 9 refer
to slots 3, 5, and 4. Slots 8 and 10 refer to 2, 10 with a wide pointer. Slot 11
is dead. Allocation 12 is a pair of references to 1 and to nowhere, 13 a
reference to 1 next to a dangling `Vec`, and 14 a pair of references to 1. Slot
15 is uninitialized. Allocation 16 is a null function pointer next to a
reference to 1. -/
private noncomputable def rhMem : MemoryState := {
  allocations := [
    rhBool 1, rhBool 2 .shared, rhSlot 3 1, rhSlot 4 1 .shared, rhSlot 5 99,
    rhSlot 6 3, rhSlot 7 5, rhSlot 8 2, rhSlot 9 4, rhWideSlot 10 2,
    { rhSlot 11 1 with live := false },
    { rhSlot 12 1 with
      bytes := List.replicate 8 (.init 0 (some 1)) ++
        List.replicate 8 (.init 0 (some 99)) },
    { rhSlot 13 1 with
      bytes := List.replicate 8 (.init 0 (some 1)) ++
        encodeVecHandleV2 profileV2TargetEndian ⟨some 99, 0, .isize⟩ 1 1 },
    { rhSlot 14 1 with bytes := List.replicate 16 (.init 0 (some 1)) },
    { rhSlot 15 1 with bytes := List.replicate 8 .uninit },
    { rhSlot 16 1 with
      bytes := List.replicate 8 (.init 0 (some 0)) ++
        List.replicate 8 (.init 0 (some 1)) }]
  nextAllocId := 100
}

private noncomputable def rhValid (reqMut : Mutability) (pointee : MirTy)
    (aid : AllocId) (off : UInt64 := 0) : Except FaultKind Unit :=
  refValidInMem rhMem reqMut pointee (.ptr ⟨some aid, off, .isize⟩)

/-- Guards `ref_holders_place_live`, `ref_holders_place_bounds`,
`ref_holders_place_align`, `ref_holders_place_mut`, `ref_holders_place_prov`,
and `ref_holders_place_known`: a reference to a holder points to a live,
in-bounds, aligned place. The model has no verdict about a mutable one to
immutable memory. -/
theorem refute_ref_holder_place :
    rhValid .shared rhHolder 11 = .error .undefined ∧
    rhValid .shared rhHolder 3 8 = .error .undefined ∧
    rhValid .shared rhHolder 14 4 = .error .undefined ∧
    rhValid .mut rhHolder 4 = .error .unsupported ∧
    rhValid .shared rhHolder 98 = .error .undefined ∧
    refValidInMem rhMem .shared rhHolder (.ptr ⟨none, 8, .isize⟩) =
      .error .undefined ∧
    rhValid .shared rhHolder 4 = .ok () ∧
    rhValid .shared rhHolder 14 8 = .ok () ∧
    rhValid .mut rhHolder 3 = .ok () :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `ref_holders_data_shape` and `ref_holders_data_length`: the walk
refuses a value that does not have the shape of its type. `decodeValV2` gives it
none. -/
theorem refute_ref_data_shape :
    refDataValidV2 rhMem [] (.option (.ref .shared .bool))
      (.ptr ⟨some 1, 0, .isize⟩) = .error .unsupported ∧
    refDataValidListV2 rhMem [] [.bool, .bool] [.bool true] =
      .error .unsupported ∧
    refDataValidListV2 rhMem [] [.bool] [.bool true] = .ok () :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `ref_holders_admitted`, `ref_holders_stored_refs`,
`ref_holders_data_deeper_refs`, `ref_holders_data_every_field`,
`ref_holders_stored_fault`, `ref_holders_bytes_fault`, and
`ref_holders_decode_fault`: every reference stored in the place, in any field
and behind further references, is valid. The model has no verdict about a place
where one is not, or whose bytes are no value, nor about one that holds more
than the walk covers. -/
theorem refute_ref_holder_stored :
    rhValid .shared rhMixed 13 = .error .unsupported ∧
    rhValid .shared rhHolder 5 = .error .unsupported ∧
    rhValid .shared rhHolder 15 = .error .unsupported ∧
    rhValid .shared rhCallback 16 = .error .unsupported ∧
    rhValid .shared (.ref .shared rhHolder) 7 = .error .unsupported ∧
    rhValid .shared rhTwo 12 = .error .unsupported ∧
    rhValid .shared (.ref .shared rhHolder) 6 = .ok () :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `ref_holders_refs_fault` and `ref_holders_ref_fault`,
`ref_holders_ref_fault_flat`, and `ref_holders_ref_fault_unchecked`: a step
whose values are not valid is undefined behavior unless one of them leads to a
place that holds references. For a reference to such a place, its own check
decides: slot 11 is dead, and slot 5 dangles. The model has no check for a
reference to a raw pointer. For any other reference it is undefined behavior
whatever else the memory holds, so a proof need only know that no reference
leads to zero bytes that Rust accepts. -/
theorem refute_refs_fault :
    let ptr (aid : AllocId) : Val := .ptr ⟨some aid, 0, .isize⟩
    let fault (ty : MirTy) (aid : AllocId) : FaultKind :=
      refFaultV2 rhMem ty (ptr aid)
    refsFaultV2 [.ref .shared .bool, .vec .bool, rhHolder] = .undefined ∧
    refsFaultV2 [.bool, .ref .shared (.ref .shared .bool)] = .unsupported ∧
    refsFaultV2 [.ref .shared (rhKeyEnum true)] = .unsupported ∧
    fault (.ref .shared rhHolder) 11 = .undefined ∧
    fault (.ref .shared rhHolder) 5 = .unsupported ∧
    fault (.ref .shared (.rawPtr .shared .bool)) 5 = .unsupported ∧
    (∀ m v, hasStaleEmptyRefV2 [] m m.allocations
        [.ref .shared (.int .isize false)] [v] = false →
      refFaultV2 m (.ref .shared (.int .isize false)) v = .undefined) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ _ h => by unfold refFaultV2; rw [h]; rfl⟩

/-- Guards `ref_holders_leads_ref`, `ref_holders_leads_buffer`,
`ref_holders_leads_element`, and `ref_holders_leads_fields`: a value leads to a
place that holds references through a reference or through the buffer of a `Box`
or `Vec`, also in an `Option` or in a field. A reference in the value itself
does not count. -/
theorem refute_leads_to_refs :
    let held := MirTy.ref .shared .bool
    [.ref .shared held, .ref .mut rhHolder, .ref .shared (rhKeyEnum false),
      .ref .shared (.vec held)].all tyLeadsToRefsV2 = true ∧
    [.box held, .vec (rhKeyEnum true)].all tyLeadsToRefsV2 = true ∧
    [.option (.ref .shared held), .array (.ref .shared held) 2,
      .unsafeCell (.box held)].all tyLeadsToRefsV2 = true ∧
    [.tuple [.bool, .ref .shared held], .struct_ ⟨9, 8, 3, [0]⟩ [.vec held],
      rhEither (.ref .shared held)].all tyLeadsToRefsV2 = true ∧
    [held, rhHolder, .option held, rhKeyEnum false, .ref .shared (.vec .bool),
      .ref .shared (.rawPtr .shared .bool)].any tyLeadsToRefsV2 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A `Bound<&[u8]>` in allocation `aid` whose key is the first byte of
allocation `to`. -/
private noncomputable def rhKeySlot (aid to : AllocId) : Allocation := {
  rhBool aid with
  alignLog2 := 3
  bytes := List.replicate 8 (.init 0 none) ++
    List.replicate 8 (.init 0 (some to)) ++
    .init 1 none :: List.replicate 7 (.init 0 none)
}

/-- Allocation 2 is a `Bound<&[u8]>` of a byte in 1. That of allocation 3
dangles, and allocation 4 has none of the bytes of one. -/
private noncomputable def rhKeyMem : MemoryState := {
  allocations := [rhBool 1, rhKeySlot 2 1, rhKeySlot 3 9,
    { rhKeySlot 4 1 with bytes := List.replicate 24 .uninit }]
  nextAllocId := 10
}

/-- Guards `stored_ref_key_fault`, `stored_ref_key_place`, and
`stored_ref_key_slot`: the model has no verdict about a reference to a `Bound`
whose key dangles or that is not initialized. A reference to no place is
undefined behavior. -/
theorem refute_stored_key_fault :
    let check (p : PtrVal) := refValidInMem rhKeyMem .shared rhKeyBound (.ptr p)
    check ⟨some 2, 0, .isize⟩ = .ok () ∧
    check ⟨some 3, 0, .isize⟩ = .error .unsupported ∧
    check ⟨some 4, 0, .isize⟩ = .error .unsupported ∧
    check ⟨some 2, 8, .isize⟩ = .error .undefined ∧
    check ⟨none, 8, .isize⟩ = .error .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `struct View<'a>(&'a [u8], usize)`. -/
private noncomputable def rhView : MirTy :=
  .struct_ ⟨21, 24, 3, [8, 0]⟩
    [.ref .shared (.slice (.int .i8 false)), .int .isize false]

/-- Guard `stored_ref_view_slice`: nor about a reference to a struct with a
counter and a slice that dangles. -/
theorem refute_stored_view_fault :
    let check (aid : AllocId) :=
      refValidInMem rhKeyMem .shared rhView (.ptr ⟨some aid, 0, .isize⟩)
    check 2 = .ok () ∧ check 3 = .error .unsupported ∧
      check 9 = .error .undefined :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `ref_holders_data_mut_thin`, `ref_holders_data_mut_slice`,
`ref_holders_data_mut_str`, and `ref_holders_data_mut_holder`: a stored `&mut`
reference points to mutable memory. -/
theorem refute_ref_data_mut :
    rhValid .shared (.option (.ref .mut .bool)) 8 = .error .unsupported ∧
    rhValid .shared (.option (.ref .mut (.slice .bool))) 10 =
      .error .unsupported ∧
    rhValid .shared (.option (.ref .mut .str)) 10 = .error .unsupported ∧
    rhValid .shared (.ref .mut rhHolder) 9 = .error .unsupported ∧
    rhValid .shared (.option (.ref .shared .bool)) 8 = .ok () ∧
    rhValid .shared (.option (.ref .shared (.slice .bool))) 10 = .ok () ∧
    rhValid .shared (.option (.ref .shared .str)) 10 = .ok () ∧
    rhValid .shared (.ref .shared rhHolder) 9 = .ok () :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Slot 1 refers to the `Box<u64>` in slot 2, whose buffer is slot 1. Slot 3
refers to slot 1. -/
private noncomputable def rhCycleMem : MemoryState := {
  allocations := [rhSlot 1 2, rhSlot 2 1, rhSlot 3 1]
  nextAllocId := 4
}

/-- Guards `ref_holders_outer_alias` and `ref_holders_data_outer_alias`: a `Box`
behind a stored reference does not own a place that the walk came through. -/
theorem refute_ref_holder_outer_alias :
    refValidInMem rhCycleMem .shared rhBoxed (.ptr ⟨some 1, 0, .isize⟩) =
      .error .unsupported ∧
    refValidInMem rhCycleMem .shared (.ref .shared rhBoxed)
      (.ptr ⟨some 3, 0, .isize⟩) = .error .unsupported :=
  ⟨rfl, rfl⟩

/-! ### References to iterators -/

/-- A slot in allocation `aid` with a wide pointer to the `len` elements of
allocation 8 from `off` on. -/
private noncomputable def rhItems (aid : AllocId) (off len : UInt8) :
    Allocation := {
  rhWideSlot aid 8 with
  bytes := .init off (some 8) :: List.replicate 7 (.init 0 (some 8)) ++
    .init len none :: List.replicate 7 (.init 0 none)
}

/-- Allocation 1 is a `bool`, 2 a `Range<usize>`, 3 an iterator over 1, and 4
one that dangles. Slots 5 to 7 refer to 2 to 4. Allocation 8 is a `[bool; 2]`.
The iterator 9 has both of its items left, and 10 only the second. -/
private noncomputable def rhIterMem : MemoryState := {
  allocations := [
    rhBool 1,
    { rhBool 2 with alignLog2 := 3, bytes := List.replicate 16 (.init 0 none) },
    rhWideSlot 3 1, rhWideSlot 4 99, rhSlot 5 2, rhSlot 6 3, rhSlot 7 4,
    { rhBool 8 with bytes := [.init 0 none, .init 1 none] },
    rhItems 9 0 2, rhItems 10 1 1]
  nextAllocId := 100
}

private noncomputable def rhIterValid (reqMut : Mutability) (pointee : MirTy)
    (aid : AllocId) : Except FaultKind Unit :=
  refValidInMem rhIterMem reqMut pointee (.ptr ⟨some aid, 0, .isize⟩)

/-- Guard `ref_holders_data_iterators`: a reference to an iterator behind a
reference is valid exactly when the slice in the iterator is. -/
theorem refute_ref_to_iterators :
    rhIterValid .shared (.ref .shared rhRange) 5 = .ok () ∧
    rhIterValid .mut (.struct_ ⟨14, 8, 3, [0]⟩ [.ref .mut rhRange]) 5 = .ok () ∧
    rhIterValid .mut (.ref .mut (rhIter .bool)) 6 = .ok () ∧
    rhIterValid .mut (.ref .mut (rhIter .bool)) 7 = .error .unsupported ∧
    rhIterValid .shared (.ref .shared rhTake) 5 = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `fn f(_: tys[0], ..) {}`, called with pointers to `aids`. -/
private noncomputable def rhIterEntry (tys : List MirTy) (aids : List AllocId) :
    Prop :=
  ValidEntryArgsV2
    { argumentCount := tys.length, locals := .unit :: tys, basicBlocks := [] }
    { args := aids.map (fun aid => .ptr ⟨some aid, 0, .isize⟩)
      callerMem := ⟨rhIterMem.allocations⟩ }

/-- `struct S<'a, 'b>(&'a mut Iter<'b, bool>)`. -/
private noncomputable def rhIterRef : MirTy :=
  .struct_ ⟨14, 8, 3, [0]⟩ [.ref .mut (rhIter .bool)]

/-- Guards `ref_holders_iterator_valid`, `ref_holders_iterator_open`, and
`ref_holders_iterator_open_fields`: the slice of an iterator behind a reference
is valid in an argument, and overlaps no `&mut` one, whether the argument is the
reference or a struct that holds it. -/
theorem refute_iterator_arguments :
    rhIterEntry [.ref .mut (rhIter .bool)] [3] ∧
    ¬ rhIterEntry [.ref .mut (rhIter .bool)] [4] ∧
    rhIterEntry [.ref .mut (rhIter .bool), .ref .shared .bool] [3, 1] ∧
    ¬ rhIterEntry [.ref .mut (rhIter .bool), .ref .mut .bool] [3, 1] ∧
    rhIterEntry [.ref .mut rhIterRef, .ref .shared .bool] [6, 1] ∧
    ¬ rhIterEntry [.ref .mut rhIterRef, .ref .mut .bool] [6, 1] :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun h => Bool.noConfusion (show false = true from h.2.2.2.2.1),
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun h => Bool.noConfusion (show false = true from h.2.2.2.2.2.1),
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun h => Bool.noConfusion (show false = true from h.2.2.2.2.2.1)⟩

/-- Guard `ref_holders_iterator_open_owner`: a reference to a `String` or to a
struct of the crate stays what it is, so that a function with such a parameter
has no more conditions on its arguments. -/
theorem refute_iterator_open_owner :
    let string := MirTy.struct_ ⟨8589934592, 24, 3, [0]⟩ [.vec (.int .i8 false)]
    let same (ty : MirTy) := MirTy.beq (openIteratorRefsV2 ty) ty
    same (.ref .shared string) = true ∧ same (.ref .mut rhHolder) = true ∧
    same (.ref .mut (rhIter .bool)) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `ref_holders_iterator_open_option`,
`ref_holders_iterator_open_array`, `ref_holders_iterator_open_cell`,
`ref_holders_iterator_open_tuple`, `ref_holders_iterator_open_struct`, and
`ref_holders_iterator_open_enum`: the same holds for an argument that has the
reference in it. -/
theorem refute_iterators_in_containers :
    let ref := MirTy.ref .mut (rhIter .bool)
    let checks (ty : MirTy) (within : Val → Val) (aid : AllocId) :=
      let body := { argumentCount := 1, locals := [.unit, ty], basicBlocks := [] }
      ValidEntryArgsV2 body
        { args := [within (.ptr ⟨some aid, 0, .isize⟩)]
          callerMem := ⟨rhIterMem.allocations⟩ }
    let option := checks (.option ref) (fun v => .optionVal (some v))
    let array := checks (.array rhIterRef 1) (fun v => .array [.tuple [v]])
    let cell := checks (.unsafeCell ref) id
    let tuple := checks (.tuple [ref]) (fun v => .tuple [v])
    let struct := checks rhIterRef (fun v => .tuple [v])
    let enum := checks (rhEither ref) (fun v => .adtVal 0 (.tuple [v]))
    (option 3 ∧ ¬ option 4) ∧ (array 3 ∧ ¬ array 4) ∧ (cell 3 ∧ ¬ cell 4) ∧
      (tuple 3 ∧ ¬ tuple 4) ∧ (struct 3 ∧ ¬ struct 4) ∧ (enum 3 ∧ ¬ enum 4) :=
  ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun h => Bool.noConfusion (show false = true from h.2.2.2.2.1)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun h => Bool.noConfusion (show false = true from h.2.2.2.2.1)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun h => Bool.noConfusion (show false = true from h.2.2.2.2.1)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun h => Bool.noConfusion (show false = true from h.2.2.2.2.1)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun h => Bool.noConfusion (show false = true from h.2.2.2.2.1)⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun h => Bool.noConfusion (show false = true from h.2.2.2.2.1)⟩⟩

/-- Guard `ref_holders_iterator_open_ref`: the same holds for a reference to the
reference. -/
theorem refute_ref_to_iterator_ref :
    let nested := MirTy.ref .mut (.ref .mut (rhIter .bool))
    rhIterEntry [nested] [6] ∧ ¬ rhIterEntry [nested] [7] ∧
    rhIterEntry [nested, .ref .shared .bool] [6, 1] ∧
    ¬ rhIterEntry [nested, .ref .mut .bool] [6, 1] :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun h => Bool.noConfusion (show false = true from h.2.2.1),
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun h => Bool.noConfusion (show false = true from h.2.2.2.2.2.1)⟩

/-- Guards `ref_holders_iterator_apart` and `ref_holders_iterator_spans`: a
caller may pass an item along with the iterator that has returned it, but not
one that the iterator has left. Two iterators may have the same items left
only if both are shared. -/
theorem refute_iterator_overlap :
    let items (mu : Mutability) :=
      MirTy.ref .mut (.struct_ ⟨4294967296 + 3, 16, 3, [0]⟩ [.ref mu (.slice .bool)])
    rhIterEntry [items .mut, .ref .mut .bool] [10, 8] ∧
    ¬ rhIterEntry [items .mut, .ref .mut .bool] [9, 8] ∧
    rhIterEntry [items .shared, items .shared] [9, 10] ∧
    ¬ rhIterEntry [items .shared, items .mut] [9, 10] :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun h => Bool.noConfusion (show false = true from h.2.2.2.2.2.1),
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun h => Bool.noConfusion (show false = true from h.2.2.2.2.2.1)⟩

/-! ### Steps of slice iterators -/

/-- What `op` gives on an iterator over `bool`s whose state, of `size` bytes,
has the fields `vs : tys` at `offs`. Each of the slices 2, 3, and 4 holds
`false` and `true`. -/
private noncomputable def rhStep (op : CoreCallOp) (args : List (MirTy × Val))
    (size : Nat) (offs : List Nat) (tys : List MirTy) (vs : List Val)
    (item : MirTy) : Option Val :=
  let ty := MirTy.struct_ ⟨4294967296 + 3, size, 3, offs⟩ tys
  match encodeValV2 profileV2TargetEndian ty (.tuple vs) with
  | .error _ => none
  | .ok bytes =>
    let elems (id : AllocId) : Allocation :=
      { rhBool id with bytes := [.init 0 none, .init 1 none] }
    let m : MemoryState := {
      allocations := [{ rhBool 1 with alignLog2 := 3, bytes := bytes },
        elems 2, elems 3, elems 4]
      nextAllocId := 5
    }
    match execCoreCallOpWithMemOutcome m op
        ((.ref .mut ty, .ptr ⟨some 1, 0, .isize⟩) :: args) (.option item) with
    | .ok v _ => some v
    | _ => none

/-- Guard `ref_holders_step_iterator_state`: every slice iterator takes a step,
and one over a single slice also from the back and past an item. The check that
an iterator is apart from the reference to it counts its `&mut` slices once. The
states are those of `Iter`, `Enumerate`, and `Zip`s of two and of three slices,
with items of both mutabilities, and of `ChunksExact` and its `Enumerate`. -/
theorem refute_iterator_steps :
    let u := rhUsize
    let bools (mu : Mutability) := MirTy.ref mu (.slice .bool)
    let whole (id : AllocId) := Val.slicePtr ⟨some id, 0, .isize⟩ 2
    let elem (id : AllocId) (off : UInt64) := Val.ptr ⟨some id, off, .isize⟩
    let gives (v : Val) := some (Val.optionVal (some v))
    [Mutability.mut, .shared].map (fun mu =>
        let item := MirTy.ref mu .bool
        let two := MirTy.tuple [item, .ref .mut .bool]
        [rhStep .sliceNext [] 16 [0] [bools mu] [whole 2] item,
          rhStep (.iterator .sliceNextBack) [] 16 [0] [bools mu] [whole 2] item,
          rhStep (.iterator .sliceNth) [(u, iteratorUsize 1)] 16 [0] [bools mu]
            [whole 2] item,
          rhStep .sliceNext [] 24 [0, 16] [bools mu, u]
            [whole 2, iteratorUsize 7] (.tuple [u, item]),
          rhStep .sliceNext [] 32 [0, 16] [bools mu, bools .mut]
            [whole 2, whole 3] two,
          rhStep .sliceNext [] 48 [0, 16, 32] [bools mu, bools .mut, bools mu]
            [whole 2, whole 3, whole 4] (.tuple [two, item])]) =
      List.replicate 2 [gives (elem 2 0), gives (elem 2 1), gives (elem 2 1),
        gives (.tuple [iteratorUsize 7, elem 2 0]),
        gives (.tuple [elem 2 0, elem 3 0]),
        gives (.tuple [.tuple [elem 2 0, elem 3 0], elem 4 0])] ∧
    rhStep .sliceNext [] 40 [0, 16, 24] [bools .shared, u, .unit]
      [whole 2, iteratorUsize 2, .unit] (bools .shared) = gives (whole 2) ∧
    rhStep .sliceNext [] 48 [0, 16, 24] [bools .shared, u, u]
      [whole 2, iteratorUsize 2, iteratorUsize 7]
      (.tuple [u, bools .shared]) =
      gives (.tuple [iteratorUsize 7, whole 2]) :=
  ⟨rfl, rfl, rfl⟩

/-! ### Footprint of the arguments -/

/-- Slots 2 and 3 both refer to the `bool` 1, and slots 4 and 5 to them. -/
private noncomputable def rhAliasMem : MemoryState := {
  allocations := [rhBool 1, rhSlot 2 1, rhSlot 3 1, rhSlot 4 2, rhSlot 5 3]
  nextAllocId := 6
}

/-- Whether two arguments of type `t` that point to slots `a` and `b` have
disjoint footprints. -/
private noncomputable def rhDisjoint (t : MirTy) (a b : AllocId) : Bool :=
  spansPairwiseDisjoint (valueAccessSpansList rhAliasMem [t, t]
    [.ptr ⟨some a, 0, .isize⟩, .ptr ⟨some b, 0, .isize⟩])

/-- Guards `ref_holders_spans`, `ref_holders_inner_span`,
`ref_holders_span_mut`, and `ref_holders_span_mut_deep`: the footprint of an
argument includes what its stored references reach, uniquely only when every
reference on the way is mutable. -/
theorem refute_ref_holder_spans :
    rhDisjoint (.ref .mut (.ref .mut .bool)) 2 3 = false ∧
    rhDisjoint (.ref .mut (.ref .mut (.ref .mut .bool))) 4 5 = false ∧
    rhDisjoint (.ref .shared (.ref .mut .bool)) 2 3 = true ∧
    rhDisjoint (.ref .shared (.ref .mut (.ref .mut .bool))) 4 5 = true ∧
    rhDisjoint (.ref .mut (.ref .shared .bool)) 2 3 = true ∧
    rhDisjoint (.ref .mut (.ref .shared .bool)) 2 2 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Boxes 2 and 3 own the `bool` 1, slots 4 and 5 refer to them, and slots 6
and 7 to the slices of one element there. Two arguments of type `t` hold the
pointers to slots 4 and 5, or `a` and `b`, each in a `wrap`. -/
private noncomputable def rhForest (t : MirTy)
    (wrap : Val → Val := fun p => p) (a : AllocId := 4) (b : AllocId := 5) :
    Bool :=
  let m := { rhAliasMem with
    allocations := rhWideSlot 6 2 :: rhWideSlot 7 3 :: rhAliasMem.allocations }
  followedTreeOkV2 [] m [t, t]
    [wrap (.ptr ⟨some a, 0, .isize⟩), wrap (.ptr ⟨some b, 0, .isize⟩)]

/-- Guards `ref_holders_roots`, `ref_holders_roots_mut`,
`ref_holders_roots_option`, `ref_holders_roots_fields`,
`ref_holders_roots_enum`, `ref_holders_roots_array`, and
`ref_holders_roots_iterators`: the buffers owned behind stored references are
part of the ownership forest, wherever the outer reference is in an argument and
also behind the slice of an iterator, and are held uniquely only when every
reference on the way is mutable. -/
theorem refute_ref_holder_roots :
    let t : MirTy := .ref .mut (.ref .mut (.box .bool))
    let iter (mu : Mutability) : MirTy := .ref .mut
      (.struct_ ⟨4294967296 + 3, 16, 3, [0]⟩ [.ref mu (.slice (.box .bool))])
    rhForest t = false ∧
    rhForest (.ref .shared (.ref .mut (.box .bool))) = true ∧
    rhForest (.option t) (fun p => .optionVal (some p)) = false ∧
    rhForest (.struct_ ⟨19, 8, 3, [0]⟩ [t]) (fun p => .tuple [p]) = false ∧
    rhForest (.tuple [t]) (fun p => .tuple [p]) = false ∧
    rhForest (rhEither t) (fun p => .adtVal 0 (.tuple [p])) = false ∧
    rhForest (.array t 1) (fun p => .array [p]) = false ∧
    rhForest (iter .mut) (a := 6) (b := 7) = false ∧
    rhForest (iter .shared) (a := 6) (b := 7) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `fn f(_: &'a t, _: &'a t, _: &dyn Tr) {}`, or one with `&mut t` and without
the last parameter, called with the pointers to slots 4 and 5. These refer to
slots 2 and 3, and there two empty `Vec`s own the same buffer 1. -/
private noncomputable def rhTwoOwners (mu : Mutability) (dyn : Bool) : Prop :=
  let t : MirTy := .ref mu (.ref .mut (.vec .bool))
  let vec (aid : AllocId) : Allocation := { rhSlot aid 1 with
    bytes := encodeVecHandleV2 .little ⟨some 1, 0, .isize⟩ 0 0 }
  let tys := if dyn then [t, t, .ref .shared (.dynTrait 1)] else [t, t]
  let objects : List Val := if dyn then [.dynPtr ⟨some 1, 0, .isize⟩ 0] else []
  let body : Body := {
    argumentCount := tys.length
    locals := .unit :: tys
    basicBlocks := [{ statements := [], terminator := .return_ }]
    identity := "takes"
    vtables := [{ traitId := 1, concreteTy := .bool, size := 1, alignLog2 := 0,
                  methods := [] }]
  }
  ValidEntryArgsV2 body {
    args := .ptr ⟨some 4, 0, .isize⟩ :: .ptr ⟨some 5, 0, .isize⟩ :: objects
    callerMem := ⟨[rhBool 1, vec 2, vec 3, rhSlot 4 2, rhSlot 5 3]⟩
  }

/-- Guards `ref_holders_entry_forest` and `ref_holders_entry_forest_dyn`: a
claim does not cover arguments that lead to two owners of one buffer through
mutable references. No other check refuses them here, because an empty `Vec` has
no bytes that could overlap. -/
theorem refute_ref_holder_entry_forest :
    ¬ rhTwoOwners .mut false ∧ ¬ rhTwoOwners .mut true ∧
    rhTwoOwners .shared false ∧ rhTwoOwners .shared true :=
  ⟨fun h => Bool.noConfusion (show false = true from h.2.2.2.2),
    fun h => Bool.noConfusion (show false = true from h.2.2.2.2.2.2),
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Guards `ref_holders_cell_ref`, `ref_holders_cell_heap`,
`ref_holders_cell_atomic`, `ref_holders_cell_inside`,
`ref_holders_cell_recursive`, `ref_holders_cell_fields`,
`ref_holders_cell_tuple`, `ref_holders_cell_union`, and `ref_holders_cell_enum`:
a value holds a reference or a buffer in a cell, wherever the cell is in it. -/
theorem refute_ptr_in_cell :
    let cell := MirTy.unsafeCell (.ref .shared .bool)
    tyHasPtrInCellV2 cell = true ∧
    tyHasPtrInCellV2 (.unsafeCell (.option (.vec .bool))) = true ∧
    tyHasPtrInCellV2 (.atomic (.ref .shared .bool)) = true ∧
    tyHasPtrInCellV2 (.option cell) = true ∧
    tyHasPtrInCellV2 (.array cell 2) = true ∧
    tyHasPtrInCellV2 (.recAdt 20 cell) = true ∧
    tyHasPtrInCellV2 (.struct_ ⟨19, 16, 3, [0, 8]⟩ [.bool, cell]) = true ∧
    tyHasPtrInCellV2 (.tuple [.bool, cell]) = true ∧
    tyHasPtrInCellV2 (.union_ ⟨21, 8, 3, [0, 0]⟩ [.bool, cell]) = true ∧
    tyHasPtrInCellV2 (.adtEnum
      ⟨10, 8, 3, .isize, true, [0], 0, .i8, false, 0, 0, .single⟩
      [.struct_ ⟨22, 8, 3, [0]⟩ [cell]]) = true ∧
    tyHasPtrInCellV2 (.unsafeCell .bool) = false ∧
    tyHasPtrInCellV2 (.struct_ ⟨19, 9, 3, [0, 8]⟩ [rhHolder, .unsafeCell .bool]) =
      false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `fn f(_: ty) {}`. -/
private noncomputable def rhIgnores (ty : MirTy) : Body := {
  argumentCount := 1
  locals := [.unit, ty]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  identity := "takes"
}

/-- Guards `ref_holders_param_cell` and `ref_holders_param_cell_call`: the
checks of the arguments do not follow a pointer in a cell, so no function has
such a parameter: a `&mut` reference beside it could lead to the same place. -/
theorem refute_ref_holder_param_cell :
    let admits (ty : MirTy) :=
      let p : Program := {
        scope := .unit, pointerWidthBits := 64, mirProfileVersion := 2
        bodies := [rhIgnores ty] }
      (BodyStaticAdmittedV2 p (rhIgnores ty), bodyCallAdmittedV2 (rhIgnores ty))
    admits (.unsafeCell (.ref .shared (.ref .mut .bool))) = (false, false) ∧
    admits (.unsafeCell (.ref .shared (.vec .bool))) = (false, false) ∧
    admits (.unsafeCell (.ref .shared .bool)) = (false, false) ∧
    admits (.unsafeCell .bool) = (true, true) ∧
    admits (.ref .shared (.ref .mut .bool)) = (true, true) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### Tree Borrows -/

private abbrev rhU64 : MirTy := .int .i64 false

/-- `struct Word<'a>(&'a mut u64)`. -/
private noncomputable def rhWord : MirTy :=
  .struct_ ⟨11, 8, 3, [0]⟩ [.ref .mut rhU64]

/-- `struct Words<'a, 'b>(&'a mut Word<'b>)`. -/
private noncomputable def rhWords : MirTy :=
  .struct_ ⟨12, 8, 3, [0]⟩ [.ref .mut rhWord]

/-- `Option<t>` for a pointer type `t`, as Tree Borrows capture lowers it: a
payload enum whose variants are the structs `⟨id + 1, ..⟩` and
`⟨id + 2, ..⟩`. -/
private noncomputable def rhOption (id : Nat) (t : MirTy) : MirTy :=
  .adtEnum ⟨id, 8, 3, .isize, true, [0, 1], 0, .isize, false, 0,
      18446744073709551615, .niche 1 0 0 0⟩
    [.struct_ ⟨id + 1, 8, 3, []⟩ [], .struct_ ⟨id + 2, 8, 3, [0]⟩ [t]]

/-- `fn(params) { stmts }` with the locals `rest` after its parameters, and the
call `call`, if any, at the end. -/
private noncomputable def rhTbBody (params rest : List MirTy)
    (stmts : List StatementKind) (call : TerminatorKind := .return_)
    (vtables : List VTableDesc := []) (implicitWrites : Bool := true) : Body := {
  argumentCount := params.length
  isUnsafe := false
  identity := "guard_mutation::tree_borrows"
  locals := .unit :: params ++ rest
  basicBlocks := [
    { statements := stmts, terminator := call },
    { statements := [], terminator := .return_ }]
  vtables := vtables
  tbMeta := { implicitWrites := implicitWrites }
}

/-- Slot 1 refers to slot 2, which refers to `target`. Slot 3 refers to the
`u64` 4, and so does slot 5. -/
private noncomputable def rhTbQuery (target : AllocId) (args : List Val) :
    Query := {
  args := args
  callerMem := ⟨[rhSlot 1 2, rhSlot 2 target, rhSlot 3 4,
    { rhBool 4 with alignLog2 := 3, bytes := List.replicate 8 (.init 0 none) },
    rhSlot 5 4]⟩
}

private abbrev rhPtr (aid : AllocId) : Val := .ptr ⟨some aid, 0, .isize⟩

/-- Guards `ref_holders_tb_spans`, `ref_holders_tb_behind`, and
`ref_holders_tb_spans_enum`: a claim about a function with the parameter
`p: &mut &Words<'_, '_>` covers the entry states in which `(**p).0` leads back
to `*p`, as well as those in which it leads elsewhere. A write through it is
undefined only in the former. A claim about
`fn(Option<&Word<'_>>, &mut u64)` covers those in which the `Word` leads to the
second argument. -/
theorem refute_tb_entry_overlap :
    ValidEntryArgsTb (rhTbBody [.ref .mut (.ref .shared rhWords)] [] [])
      (rhTbQuery 3 [rhPtr 1]) ∧
    ValidEntryArgsTb (rhTbBody [.ref .mut (.ref .shared rhWords)] [] [])
      (rhTbQuery 1 [rhPtr 1]) ∧
    ValidEntryArgsTb
      (rhTbBody [rhOption 20 (.ref .shared rhWord), .ref .mut rhU64] [] [])
      (rhTbQuery 3 [.adtVal 1 (.tuple [rhPtr 3]), rhPtr 4]) :=
  ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩,
    ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩⟩

/-- Guard `ref_holders_tb_key`: a byte key behind a reference counts as every
model counts it. The slice behind `&&[u8]` must not overlap a `&mut [u8]`
argument. -/
theorem refute_tb_entry_key :
    let u8 : MirTy := .int .i8 false
    let slot : Allocation :=
      { rhSlot 1 2 with
        bytes := List.replicate 8 (.init 0 (some 2)) ++
          (.init 2 none :: List.replicate 7 (.init 0 none)) }
    let bytes : Allocation := { rhBool 2 with bytes := List.replicate 4 (.init 0 none) }
    let mem : MemoryState := { allocations := [slot, bytes], nextAllocId := 3 }
    let disjoint (off : UInt64) : Bool :=
      spansPairwiseDisjoint (tbEntryValueSpans {} mem 1
        [.ref .shared (.ref .shared (.slice u8)), .ref .mut (.slice u8)]
        [rhPtr 1, .slicePtr ⟨some 2, off, .isize⟩ 2])
    disjoint 1 = false ∧ disjoint 2 = true :=
  ⟨rfl, rfl⟩

/-- Guard `ref_holders_tb_gate`: without implicit writes, arguments may overlap
unless one of them holds or leads to a `Vec` or `Box`. A stored reference does
not count. -/
theorem refute_tb_entry_gate :
    [.ref .mut rhWord, .ref .shared rhWords, .ref .mut (.ref .mut rhU64),
      .ref .mut (rhOption 20 (.ref .mut rhU64)),
      .ref .shared (.array rhWord 2)].any tyReachesHeapTb = false ∧
    [.box rhU64, .ref .mut (.vec rhU64), .ref .shared (.option (.box rhU64))].all
      tyReachesHeapTb = true ∧
    ValidEntryArgsTb
      (rhTbBody [.ref .mut rhU64, .ref .mut rhU64, .ref .mut rhWord] [] []
        (implicitWrites := false))
      (rhTbQuery 3 [rhPtr 4, rhPtr 4, rhPtr 5]) :=
  ⟨rfl, rfl, rfl, rfl, rfl,
    fun h => absurd h (fun h : false = true => nomatch h), rfl⟩

/-- `dyn Tr` for `u64`. -/
private noncomputable def rhVTable : VTableDesc :=
  { traitId := 1, concreteTy := rhU64, size := 8, alignLog2 := 3, methods := [] }

/-- Guards `ref_holders_tb_forest` and `ref_holders_tb_forest_dyn`: a stored
reference may lead into the buffer that another argument owns. -/
theorem refute_tb_entry_forest :
    ValidEntryArgsTb (rhTbBody [.ref .shared rhWord, .box rhU64] [] [])
      (rhTbQuery 3 [rhPtr 5, .boxPtr ⟨some 4, 0, .isize⟩ none]) ∧
    ValidEntryArgsTb
      (rhTbBody [.ref .shared rhWord, .box rhU64, .ref .shared (.dynTrait 1)] []
        [] (vtables := [rhVTable]))
      (rhTbQuery 3 [rhPtr 5, .boxPtr ⟨some 4, 0, .isize⟩ none,
        .dynPtr ⟨some 3, 0, .isize⟩ 0]) :=
  ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩⟩

/-- Guard `ref_holders_tb_view_forest`: a view in a `Vec` of slices may lead
into the buffer that a `Box` behind a stored reference owns. Slot 4 refers to
slot 2, which holds a `Box` of the byte 1, and the `Vec` in the buffer 6 has a
view of that byte. -/
theorem refute_tb_entry_view_forest :
    let u8 : MirTy := .int .i8 false
    let view : List AllocByte := List.replicate 8 (.init 0 (some 1)) ++
      (.init 1 none :: List.replicate 7 (.init 0 none))
    let mem : MemoryState := { rhAliasMem with
      allocations := { rhBool 6 with alignLog2 := 3, bytes := view ++ view } ::
        rhAliasMem.allocations
      nextAllocId := 7 }
    let slices : MirTy := .struct_ ⟨13, 32, 3, [0, 16]⟩
      [.ref .shared (.slice u8), .ref .shared (.slice u8)]
    entryRefsValidTb {} mem 1
      [.vec slices, .ref .mut (.ref .mut (.box .bool))]
      [.vec ⟨some 6, 0, .isize⟩ 1 1, rhPtr 4] = true :=
  rfl

/-! ### Pointers that a call leaves in caller memory -/

/-- The caller's memory: slot 2 refers to the `bool` 1, and slot 7, which no
argument reaches, to the first byte of the buffer 6. -/
private noncomputable def rhCallerMem : CallerMemory :=
  ⟨[rhBool 1, rhSlot 2 1, rhBool 6, rhSlot 7 6]⟩

/-- What the caller has after a call that stored a reference to `target` in
slot 2, and in slot 7 one to the byte `off` of the buffer 6 that was there.
Buffer 3 comes from the call, which made and freed 4, freed the caller's buffer
6, and kept its locals and its `.rodata`, such as 5, to itself. -/
private noncomputable def rhExitMem (target : AllocId) (off : UInt8 := 0) :
    CallerMemory :=
  ⟨[rhBool 1, rhSlot 2 target, { rhBool 6 with live := false },
    { rhSlot 7 6 with
      bytes := .init off (some 6) :: List.replicate 7 (.init 0 (some 6)) },
    rhBool 3, { rhSlot 4 6 with live := false }]⟩

private noncomputable def rhLeavesUsable (target : AllocId)
    (off : UInt8 := 0) : Bool :=
  leavesUsablePtrsV2 rhCallerMem (rhExitMem target off)

/-- Guards `ref_holders_exit_freed` and `ref_holders_exit_dropped`: a call may
write no pointer in the caller's memory to a buffer that it made and freed, or
to its `.rodata` and its locals. It may write one to a buffer that the caller
gets or to a function, and the buffers that it freed may hold any pointer. -/
theorem refute_exit_unusable_ptr :
    rhLeavesUsable 4 = false ∧
    rhLeavesUsable 5 = false ∧
    rhLeavesUsable 3 = true ∧
    rhLeavesUsable 0 = true ∧
    rhLeavesUsable 1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `ref_holders_exit_gained_provenance`,
`ref_holders_exit_gained_offset`, and `ref_holders_exit_every_byte`: nor may it
write one to a buffer of the caller that it freed, over a pointer to other
memory or over one to another byte of the buffer, wherever that lies in the
caller's memory. Slot 7 may keep the pointer that it had. -/
theorem refute_exit_gained_ptr :
    rhLeavesUsable 6 = false ∧
    rhLeavesUsable 1 1 = false ∧
    rhLeavesUsable 1 0 = true ∧
    bytesGainUnusablePtrV2 (rhExitMem 1).allocations [.uninit, .init 0 (some 4)]
      [.uninit, .init 0 (some 6)] = true ∧
    bytesGainUnusablePtrV2 (rhExitMem 1).allocations [.uninit, .init 0 (some 6)]
      [.uninit, .init 0 (some 6)] = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `ref_holders_exit_return` and `ref_holders_exit_unwind`: a caller
goes on after a return and after an unwind, but not after an abort. -/
theorem refute_exit_outcomes :
    leavesCallerSafeV2 rhCallerMem (.returned ⟨.unit, rhExitMem 4⟩) = false ∧
    leavesCallerSafeV2 rhCallerMem (.unwound (rhExitMem 4)) = false ∧
    leavesCallerSafeV2 rhCallerMem (.aborted (rhExitMem 4)) = true :=
  ⟨rfl, rfl, rfl⟩

/-- `fn f(slot: &mut &bool)`, which stores a reference to its local there, as
only `unsafe` code can. -/
private noncomputable def rhStoreBody : Body := {
  argumentCount := 1
  locals := [.unit, .ref .mut (.ref .shared .bool), .bool, .ref .shared .bool]
  basicBlocks := [{
    statements := [
      .assign ⟨2, []⟩ (.use (.constant ⟨.bool, .scalar 1⟩)),
      .assign ⟨3, []⟩ (.ref .shared ⟨2, []⟩),
      .assign ⟨1, [.deref]⟩ (.use (.copy ⟨3, []⟩))]
    terminator := .return_ }]
  identity := "guard_mutation::store"
}

private noncomputable def rhStoreProg (scope : VerificationScope) : Program := {
  scope := scope
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [rhStoreBody]
}

private noncomputable def rhStoreQuery : Query :=
  ⟨[.ptr ⟨some 2, 0, .isize⟩], ⟨[rhBool 1, rhSlot 2 1]⟩⟩

/-- The memory that the call leaves: the slot refers to the local, whose
allocation is gone. -/
private noncomputable def rhStoreExit : CallerMemory :=
  ⟨[rhBool 1, rhSlot 2 3]⟩

private theorem rhStore_behavior (scope : VerificationScope) :
    BehaviorV2 (entryProgForBody (rhStoreProg scope) 0) rhStoreQuery
      (.returned ⟨.unit, rhStoreExit⟩) := by
  change ∃ s : State, ReachesV2 (rhStoreProg scope) _ s ∧
    StepV2 (rhStoreProg scope) s (.done (.returned ⟨.unit, rhStoreExit⟩))
  cases scope <;>
    exact ⟨_, .tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩)
      ⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩

/-- Guards `ref_holders_exit_params`, `ref_holders_exit_outcome`,
`ref_holders_exit_safe_fn`, `ref_holders_exit_claim`, `ref_holders_exit_crate`,
and `ref_holders_exit_unit`: no specification makes the claim true about a crate
or a unit with a function that leaves its caller such a reference, although the
call returns without a fault. -/
theorem refute_exit_claim (specs : SpecsV2) :
    ¬ CrateTheoremV2 ⟨rhStoreProg .crate, specs⟩ ∧
    ¬ UnitTheoremV2 ⟨rhStoreProg .unit, specs⟩ :=
  have hExits (scope : VerificationScope) :
      ¬ LeavesCallersSafeV2 (rhStoreProg scope) specs.safety :=
    fun h => Bool.noConfusion (h 0 rhStoreBody rfl rfl rhStoreQuery
      ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun h => Bool.noConfusion h) _
      (rhStore_behavior scope))
  ⟨fun ⟨_, h⟩ =>
    have h : ProgramVerifiedV2 (rhStoreProg .crate) specs ∧
      LeavesCallersSafeV2 (rhStoreProg .crate) specs.safety := h
    hExits _ h.2,
   fun ⟨_, h⟩ =>
    have h : ProgramVerifiedV2 (rhStoreProg .unit) specs ∧
      LeavesCallersSafeV2 (rhStoreProg .unit) specs.safety := h
    hExits _ h.2⟩

end GuardMutation
