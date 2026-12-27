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

The conditions on raw pointers that `Trusted.MirSemantics.Boundary` has for the
bodies of a concurrent program: a cast keeps the reach of a pointer, and no
operation shows an address as data.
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

/-! ## Addresses as Data -/

noncomputable def wordTy : MirTy := .int .isize false
noncomputable def rawWordTy : MirTy := .rawPtr .mut wordTy

/-- `*mut AtomicPtr<u8>`. -/
noncomputable def rawAtomicPtrTy : MirTy := .rawPtr .mut (.atomic rawU8Ty)

/-- `_0 = copy _1` with a cast of the kind `kind`. -/
noncomputable def castTo (kind : CastKind) (dst : MirTy) : StatementKind :=
  .assign ⟨0, []⟩ (.cast kind (.copy ⟨1, []⟩) dst)

/-- Anti-overreach canary: a pointer to an integer may become one to another
type without an address, and a pointer to an `AtomicPtr<u8>` keeps its type. -/
theorem positive_boundary_v2_address :
    bodyHidesAddressesV2 (rawPtrExtentBody rawWordTy rawU8Ty
      [castTo .ptrToPtr rawU8Ty] (.goto 1)) = true ∧
    bodyHidesAddressesV2 (rawPtrExtentBody rawWordTy rawU8Ty
      [castTo .transmute rawU8Ty] (.goto 1)) = true ∧
    bodyHidesAddressesV2 (rawPtrExtentBody rawAtomicPtrTy rawAtomicPtrTy []
      rawPtrCastCall) = true :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `boundary_v2_concurrent_ptr_to_int`: `p as usize`. -/
theorem refute_boundary_v2_concurrent_ptr_to_int :
    bodyHidesAddressesV2 (rawPtrExtentBody rawU8Ty wordTy
      [castTo .ptrToInt wordTy] (.goto 1)) = false :=
  rfl

/-- Guard `boundary_v2_address_cast_as`: `p as *mut AtomicPtr<u8>` for a
`p : *mut usize`. -/
theorem refute_boundary_v2_address_cast_as :
    bodyHidesAddressesV2 (rawPtrExtentBody rawWordTy rawAtomicPtrTy
      [castTo .ptrToPtr rawAtomicPtrTy] (.goto 1)) = false :=
  rfl

/-- Guard `boundary_v2_address_cast_transmute`: the same with
`mem::transmute`. -/
theorem refute_boundary_v2_address_cast_transmute :
    bodyHidesAddressesV2 (rawPtrExtentBody rawWordTy rawAtomicPtrTy
      [castTo .transmute rawAtomicPtrTy] (.goto 1)) = false :=
  rfl

/-- Guard `boundary_v2_address_cast_call`: the same with `<*mut T>::cast`. -/
theorem refute_boundary_v2_address_cast_call :
    bodyHidesAddressesV2 (rawPtrExtentBody rawWordTy rawAtomicPtrTy []
      rawPtrCastCall) = false :=
  rfl

/-- Guard `boundary_v2_address_cast_source`: a pointer to an `AtomicPtr<u8>` may
not become one to an integer. -/
theorem refute_boundary_v2_address_cast_source :
    rawPtrCastHidesAddressV2 (some rawAtomicPtrTy) (some rawWordTy) = false :=
  rfl

/-- Guard `boundary_v2_address_cast_target`: nor the other way around. -/
theorem refute_boundary_v2_address_cast_target :
    rawPtrCastHidesAddressV2 (some rawWordTy) (some rawAtomicPtrTy) = false :=
  rfl

/-- Guard `boundary_v2_address_cast_not_raw`: a reference or a function pointer
may not become a raw pointer. -/
theorem refute_boundary_v2_address_cast_not_raw :
    rawPtrCastHidesAddressV2 (some (.ref .shared wordTy)) (some rawWordTy) =
        false ∧
      rawPtrCastHidesAddressV2 (some (.fnPtr 1)) (some rawWordTy) = false :=
  ⟨rfl, rfl⟩

/-- Guard `boundary_v2_address_type`: these types have an address in them. -/
theorem refute_boundary_v2_address_type :
    ([.ref .shared u8Ty, rawU8Ty, .fnPtr 1, .vec u8Ty, .box u8Ty, .recSelf 1,
      .dynTrait 1, .dynMetadata 1, .fmtFormatter, .opaqueBoxedError,
      .opaquePanicLocation,
      .opaqueHandle { id := 1, size := 8, alignLog2 := 3, fieldOffsets := [] },
      .unsupported] : List MirTy).any tyHoldsNoAddressV2 = false :=
  rfl

/-- Guard `boundary_v2_address_type_part`: so do these types that are made of
another one. -/
theorem refute_boundary_v2_address_type_part :
    ([.slice (.fnPtr 1), .array (.fnPtr 1) 1, .rangeTo (.fnPtr 1),
      .rangeFrom (.fnPtr 1), .range (.fnPtr 1), .option (.fnPtr 1),
      .recAdt 1 (.fnPtr 1), .unsafeCell (.fnPtr 1), .atomic rawU8Ty] :
      List MirTy).any tyHoldsNoAddressV2 = false :=
  rfl

/-- The layout of a struct or a union with two words. -/
noncomputable def twoWords : StructLayout :=
  { id := 2, size := 16, alignLog2 := 3, fieldOffsets := [0, 8] }

/-- An enum with the variants `variants`, each of two words. -/
noncomputable def enumTy (variants : List MirTy) : MirTy :=
  .adtEnum
    { id := 3, size := 16, alignLog2 := 3, discrWidth := .isize
      discrSigned := true, discriminants := [0, 1], tagOffset := 0
      tagWidth := .i64, tagSigned := false, tagValidStart := 0
      tagValidEnd := 1, encoding := .direct }
    variants

/-- Guard `boundary_v2_address_type_fields`: a type with fields holds an address
if one of them does. -/
theorem refute_boundary_v2_address_type_fields :
    ([.tuple [.fnPtr 1], .struct_ twoWords [.fnPtr 1],
      .union_ twoWords [.fnPtr 1], enumTy [.fnPtr 1]] :
      List MirTy).any tyHoldsNoAddressV2 = false :=
  rfl

/-- Guard `boundary_v2_address_type_later_field`: it need not be the first
one. -/
theorem refute_boundary_v2_address_type_later_field :
    tyHoldsNoAddressV2 (.struct_ twoWords [wordTy, .fnPtr 1]) = false :=
  rfl

/-- Guard `boundary_v2_address_cell`: a cell and an atomic. -/
theorem refute_boundary_v2_address_cell :
    ([.unsafeCell wordTy, .atomic wordTy] : List MirTy).all tyHoldsCellV2 =
      true :=
  rfl

/-- Guard `boundary_v2_address_cell_part`: a cell in these types, also in what a
`Vec` or a `Box` owns. -/
theorem refute_boundary_v2_address_cell_part :
    ([.slice (.unsafeCell wordTy), .array (.unsafeCell wordTy) 1,
      .vec (.unsafeCell wordTy), .box (.unsafeCell wordTy),
      .rangeTo (.unsafeCell wordTy), .rangeFrom (.unsafeCell wordTy),
      .range (.unsafeCell wordTy), .option (.unsafeCell wordTy),
      .recAdt 1 (.unsafeCell wordTy)] : List MirTy).all tyHoldsCellV2 = true :=
  rfl

/-- Guard `boundary_v2_address_cell_fields`: a cell in a field. -/
theorem refute_boundary_v2_address_cell_fields :
    ([.tuple [.unsafeCell wordTy], .struct_ twoWords [.unsafeCell wordTy],
      .union_ twoWords [.unsafeCell wordTy], enumTy [.unsafeCell wordTy]] :
      List MirTy).all tyHoldsCellV2 = true :=
  rfl

/-- Guard `boundary_v2_address_cell_later_field`: it need not be the first
one. -/
theorem refute_boundary_v2_address_cell_later_field :
    tyHoldsCellV2 (.struct_ twoWords [wordTy, .unsafeCell wordTy]) = true :=
  rfl

/-- `enum Slot { Word(UnsafeCell<usize>), Call(fn()) }`. -/
noncomputable def slotTy : MirTy :=
  let variant (field : MirTy) : MirTy :=
    .struct_ { id := 4, size := 16, alignLog2 := 3, fieldOffsets := [8] }
      [field]
  enumTy [variant (.unsafeCell wordTy), variant (.fnPtr 1)]

/-- Guard `boundary_v2_address_enum`: `Slot` could show its function pointer
through the cell. -/
theorem refute_boundary_v2_address_enum :
    tyEnumsHideAddressV2 slotTy = false :=
  rfl

/-- Guard `boundary_v2_address_enum_variant`: so could a `Slot` that a variant
of another enum refers to. -/
theorem refute_boundary_v2_address_enum_variant :
    tyEnumsHideAddressV2 (enumTy [.ref .shared slotTy]) = false :=
  rfl

/-- Guard `boundary_v2_address_enum_fields`: or a field of another type. -/
theorem refute_boundary_v2_address_enum_fields :
    ([.tuple [slotTy], .struct_ twoWords [slotTy], .union_ twoWords [slotTy]] :
      List MirTy).any tyEnumsHideAddressV2 = false :=
  rfl

/-- Guard `boundary_v2_address_enum_later_field`: it need not be the first
one. -/
theorem refute_boundary_v2_address_enum_later_field :
    tyEnumsHideAddressV2 (.struct_ twoWords [wordTy, slotTy]) = false :=
  rfl

/-- Guard `boundary_v2_address_enum_part`: or one behind a pointer or in another
type with one part. -/
theorem refute_boundary_v2_address_enum_part :
    ([.ref .shared slotTy, .rawPtr .mut slotTy, .slice slotTy, .array slotTy 1,
      .vec slotTy, .box slotTy, .rangeTo slotTy, .rangeFrom slotTy,
      .range slotTy, .option slotTy, .recAdt 1 slotTy, .unsafeCell slotTy,
      .atomic slotTy] : List MirTy).any tyEnumsHideAddressV2 = false :=
  rfl

/-- Guard `boundary_v2_address_variant_borrow`: `&raw mut` of the integer in an
enum whose other variant has a function pointer, also if the enum is a field. -/
theorem refute_boundary_v2_address_variant_borrow :
    let variant (id : Nat) (field : MirTy) : MirTy :=
      .struct_ { id := id, size := 16, alignLog2 := 3, fieldOffsets := [8] }
        [field]
    let ty := enumTy [variant 4 wordTy, variant 5 (.fnPtr 1)]
    let hidden (outer : MirTy) (path : List ProjectionElem) : Bool :=
      bodyHidesAddressesV2 (rawPtrExtentBody outer rawWordTy
        [.assign ⟨0, []⟩ (.addressOf .mut
          ⟨1, path ++ [.downcast 0, .field 0 wordTy]⟩)] (.goto 1))
    (hidden ty [] || hidden (.struct_ twoWords [ty]) [.field 0 ty]) = false :=
  rfl

/-- Guard `boundary_v2_address_enum_local`: no local may have such a type. -/
theorem refute_boundary_v2_address_enum_local :
    bodyHidesAddressesV2 (rawPtrExtentBody slotTy .unit [] (.goto 1)) = false :=
  rfl

end GuardMutation
