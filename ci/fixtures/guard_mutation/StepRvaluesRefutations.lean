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
import Trusted.MirSemantics.Step.RvaluesV2
import StepRvaluesSanity

/-!
# Leaf Guard Refutations for `Trusted.MirSemantics.Step.RvaluesV2`

Direct-call negative refutations decoupled from `Boundary.lean` and
`GuardRefuteBase.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- A Location reborrow preserves just the external identity. It cannot
change mutability, change the type, or use a modeled allocation as a
location. No raw slot bytes or tag for the hidden object are available. -/
theorem refute_step_v2_panic_location_reborrow :
    let loc := MirTy.opaquePanicLocation
    let value := Val.ptr ⟨some 0, 7, .isize⟩
    let slot := LocalSlot.immediate (some value)
    let mem : MemoryState := { nextAllocId := 1, allocations := [] }
    let st : StateTb :=
      { frames := [], nextFrameId := 1, nextTag := 1
        tbState := { frames := [], allocTrees := [] }
        memTags := [], allocRootTags := [], mem := mem }
    let place : Place := ⟨0, [.deref]⟩
    evalRvalueV2 [loc] [slot] mem loc (.ref .shared place) =
      .ok (value, [slot], mem) ∧
    evalRvalueV2 [.opaqueBoxedError] [slot] mem loc (.ref .shared place) =
      .error .unsupported ∧
    evalRvalueV2 [loc] [slot] mem loc (.ref .shared ⟨0, []⟩) =
      .error .unsupported ∧
    evalRefRvalueTb { implicitWrites := false } 0 [loc] [slot] [.none] st
        loc .shared place = .ok (value, .none, [slot], [.none], st) ∧
    reborrowPanicLocation slot loc .mut = .error .unsupported ∧
    reborrowPanicLocation slot .opaqueBoxedError .shared = .error .unsupported ∧
    reborrowPanicLocation (.immediate none) loc .shared = .error .undefined ∧
    reborrowPanicLocation (.indirect ⟨1, 0⟩) loc .shared = .error .unsupported ∧
    reborrowPanicLocation (.immediate (some (.ptr ⟨some 1, 0, .isize⟩)))
      loc .shared = .error .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `step_v2_offset_dst_type`: `Offset` on a `*const u8` operand fails
closed when the destination local has a different raw-pointer type
(`*mut u64`). -/
theorem refute_step_v2_offset_dst_type :
    (match evalRvalueV2
        [.unit, .rawPtr .shared (.int .i8 false), .rawPtr .mut (.int .i64 false)]
        [.immediate (some .unit), .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
          .immediate none]
        { allocations := [{
            allocId := 1
            alignLog2 := 0
            mutability := .mut
            bytes := [.init 0 none, .init 0 none]
            live := true
          }], nextAllocId := 2 }
        (.rawPtr .mut (.int .i64 false))
        (.binaryOp .offset (.copy { localId := 1, projection := [] })
          (.constant ⟨.int .isize true, .scalar (BitVec.ofNat 128 1)⟩)) with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_ptr_cast_const_to_mut`: `PtrToPtr` casts from `*const u32`
to `*mut u32`, from `*const [u8]` to `*mut [u8]`, and from `*const [u8]` to
`*mut [u16]` fail closed, so `&raw const x as *mut T` cannot write to an
immutable binding `x`. -/
theorem refute_step_v2_ptr_cast_const_to_mut :
    (match evalRvalueV2
        [.unit, .rawPtr .shared (.int .i32 false), .rawPtr .mut (.int .i32 false)]
        [.immediate (some .unit), .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
          .immediate none]
        { allocations := [{
            allocId := 1
            alignLog2 := 2
            mutability := .mut
            bytes := List.replicate 4 (.init 0 none)
            live := true
          }], nextAllocId := 2 }
        (.rawPtr .mut (.int .i32 false))
        (.cast .ptrToPtr (.copy { localId := 1, projection := [] })
          (.rawPtr .mut (.int .i32 false))) with
     | .error .unsupported => True
     | _ => False) ∧
    (match evalPtrToPtrCastV2 (.rawPtr .shared (.slice (.int .i8 false)))
        (.slicePtr ⟨some 1, 0, .isize⟩ 4) (.rawPtr .mut (.slice (.int .i8 false))) with
     | .error .unsupported => True
     | _ => False) ∧
    (match evalPtrToPtrCastV2 (.rawPtr .shared (.slice (.int .i8 false)))
        (.slicePtr ⟨some 1, 0, .isize⟩ 4) (.rawPtr .mut (.slice (.int .i16 false))) with
     | .error .unsupported => True
     | _ => False) :=
  ⟨trivial, trivial, trivial⟩

/-- Guard `step_v2_raw_borrow_mut_through_const`: `&raw mut *p` through a
`*const u8` faults with `.undefined` instead of yielding a `*mut u8`. -/
theorem refute_step_v2_raw_borrow_mut_through_const :
    (match evalAddressOfRvalueV2
        [.unit, .rawPtr .shared (.int .i8 false), .rawPtr .mut (.int .i8 false)]
        [.immediate (some .unit), .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
          .immediate none]
        { allocations := [{
            allocId := 1
            alignLog2 := 0
            mutability := .mut
            bytes := [.init 0 none]
            live := true
          }], nextAllocId := 2 }
        (.rawPtr .mut (.int .i8 false)) .mut
        { localId := 1, projection := [.deref] } with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_unsize_shared_to_mut`: `CastKind.unsize` rejects widening a
shared `&[T; N]` into `&mut [T]` as `.undefined` even on a `.mut`
allocation. -/
theorem refute_step_v2_unsize_shared_to_mut :
    (match evalRvalueV2
        [.ref .mut (.slice (.int .i8 false)),
         .ref .shared (.array (.int .i8 false) 2)]
        [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
        { allocations := [{
            allocId := 1
            alignLog2 := 0
            mutability := .mut
            bytes := [.init 1 none, .init 2 none]
            live := true
          }], nextAllocId := 2 }
        (.ref .mut (.slice (.int .i8 false)))
        (.cast .unsize (.copy ⟨1, []⟩) (.ref .mut (.slice (.int .i8 false)))) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_unsize_raw_shared_to_mut`: `CastKind.unsize` rejects
widening `*const [T; N]` into `*mut [T]` as `.undefined`. -/
theorem refute_step_v2_unsize_raw_shared_to_mut :
    (match evalRvalueV2
        [.rawPtr .mut (.slice (.int .i8 false)),
         .rawPtr .shared (.array (.int .i8 false) 2)]
        [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
        { allocations := [{
            allocId := 1
            alignLog2 := 0
            mutability := .mut
            bytes := [.init 1 none, .init 2 none]
            live := true
          }], nextAllocId := 2 }
        (.rawPtr .mut (.slice (.int .i8 false)))
        (.cast .unsize (.copy ⟨1, []⟩) (.rawPtr .mut (.slice (.int .i8 false)))) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_unsize_src_mut_valid`: `CastKind.unsize` validates the
source `&mut [T; N]` at `srcMut` (`.mut`), faulting `.undefined` over a
`.shared` allocation even when the destination slice is `&[T]` (`.shared`). -/
theorem refute_step_v2_unsize_src_mut_valid :
    (match evalRvalueV2
        [.ref .shared (.slice (.int .i8 false)),
         .ref .mut (.array (.int .i8 false) 2)]
        [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
        { allocations := [{
            allocId := 1
            alignLog2 := 0
            mutability := .shared
            bytes := [.init 1 none, .init 2 none]
            live := true
          }], nextAllocId := 2 }
        (.ref .shared (.slice (.int .i8 false)))
        (.cast .unsize (.copy ⟨1, []⟩)
          (.ref .shared (.slice (.int .i8 false)))) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_rodata_bytes_data_ty_only`: evaluating `ConstLit.rodataBytes`
at a reference type fails closed with `.error .unsupported` instead of decoding
a null or dangling reference. -/
theorem refute_step_v2_rodata_bytes_data_ty_only :
    (match evalOperandToSlotV2
        [.unit]
        [.immediate none]
        emptyMemory
        (.constant ⟨.ref .mut (.int .i8 false),
          .rodataBytes (List.replicate 8 (.init 0))⟩) with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_borrow_deref_projection_ub`: borrowing an out-of-bounds
constant index below a dereferenced `&mut [u8; 4]` (`&(*_1)[4]`) faults with
`.undefined` (the `projectMemoryLayoutV2` fault), not `.unsupported`. -/
theorem refute_step_v2_borrow_deref_projection_ub :
    (match placeAddrV2 [.unit, .ref .mut (.array (.int .i8 false) 4)]
        [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
        emptyMemory true 1 [.deref, .constantIndex 4 5 false] with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_fake_address_of_ref_validity`: `evalFakeAddressOfRvalueV2`
must validate `refValidInMem` when dereferencing a reference base local,
faulting `.undefined` on a null `&mut [u8]`. -/
theorem refute_step_v2_fake_address_of_ref_validity :
    (match evalFakeAddressOfRvalueV2
        [
          .unit,
          .ref .mut (.slice (.int .i8 false)),
          .rawPtr .shared (.slice (.int .i8 false))
        ]
        [
          .immediate (some .unit),
          .immediate (some (.slicePtr ⟨none, 0, .isize⟩ 0)),
          .immediate none
        ]
        { allocations := [], nextAllocId := 1 }
        (.rawPtr .shared (.slice (.int .i8 false)))
        { localId := 1, projection := [.deref] } with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_option_discriminant_dst_ty`: projected `Option` discriminant
returns `0isize`/`1isize` for `isize` destination and rejects mismatched
`dstTy` with `.unsupported`. -/
theorem refute_step_v2_option_discriminant_dst_ty :
    let optU8Ty : MirTy := .option (.int .i8 false)
    let tupTy : MirTy := .tuple [optU8Ty, .int .i8 false]
    let locals : List LocalSlot := [
      .immediate (some (.tuple [.optionVal (some (.scalar ⟨.i8, false, 9⟩)),
        .scalar ⟨.i8, false, 1⟩]))
    ]
    let place : Place := { localId := 0, projection := [.field 0 optU8Ty] }
    evalRvalueV2 [tupTy] locals MemoryState.empty (.int .i8 false)
      (.discriminant place) = .error .unsupported ∧
    evalRvalueV2 [tupTy] locals MemoryState.empty (.int .isize true)
      (.discriminant place) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩, locals,
        MemoryState.empty) :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_ptr_metadata_str_dst_ty`:
`evalRvalueV2` `.unaryOp .ptrMetadata` on `&str` requires `usize` destination
type, returning `.ok` on `usize` and failing closed as `.error .unsupported` on
non-`usize` destinations. -/
theorem refute_step_v2_ptr_metadata_str_dst_ty :
    let localsTys : List MirTy := [.int .isize false, .ref .shared .str]
    let validStr : Val := .slicePtr ⟨some 2, 0, .isize⟩ 2
    let locals : List LocalSlot := [.immediate none, .immediate (some validStr)]
    let mem : MemoryState := {
      nextAllocId := 3
      allocations := [{
        allocId := 2
        bytes := [.init 111 none, .init 107 none]
        alignLog2 := 0
        mutability := .shared
        live := true
      }]
    }
    evalRvalueV2 localsTys locals mem (.int .isize false)
      (.unaryOp .ptrMetadata (.copy { localId := 1, projection := [] })) =
      .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 2⟩, locals, mem) ∧
    evalRvalueV2 localsTys locals mem .bool
      (.unaryOp .ptrMetadata (.copy { localId := 1, projection := [] })) =
      .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_ptr_metadata_str_ref_valid`:
`evalRvalueV2` `.unaryOp .ptrMetadata` on `&str` validates `refValidInMem` on
the source slice, faulting `.error .undefined` on a dangling `&str` pointer. -/
theorem refute_step_v2_ptr_metadata_str_ref_valid :
    let localsTys : List MirTy := [.int .isize false, .ref .shared .str]
    let danglingStr : Val := .slicePtr ⟨some 99, 0, .isize⟩ 3
    let locals : List LocalSlot :=
      [.immediate none, .immediate (some danglingStr)]
    evalRvalueV2 localsTys locals MemoryState.empty (.int .isize false)
      (.unaryOp .ptrMetadata (.copy { localId := 1, projection := [] })) =
      .error .undefined :=
  rfl

/-- Guard `step_v2_aggregate_unit_empty_fields`: `Rvalue.aggregateTuple` with
a non-empty operand list targeting `MirTy.unit` must fault `.unsupported`. -/
theorem refute_step_v2_aggregate_unit_empty_fields :
    (match evalRvalueV2 [.unit] [.immediate none] emptyMemory .unit
        (.aggregateTuple [.constant ⟨.bool, .scalar 1⟩]) with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Helper memory holding a live outer `&u32` slot (allocId 2) pointing to a
live initialized `u32` (allocId 1, value `7`) and a second outer slot
(allocId 3) pointing to a dead `u32` allocation (allocId 4). -/
private noncomputable def nestedU32Mem : MemoryState :=
  let liveInnerPtrBytes : List AllocByte :=
    [.init 0 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1),
     .init 0 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1)]
  let deadInnerPtrBytes : List AllocByte :=
    [.init 0 (some 4), .init 0 (some 4), .init 0 (some 4), .init 0 (some 4),
     .init 0 (some 4), .init 0 (some 4), .init 0 (some 4), .init 0 (some 4)]
  { allocations := [
      { allocId := 1, alignLog2 := 2, mutability := .shared,
        bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none],
        live := true },
      { allocId := 2, alignLog2 := 3, mutability := .mut,
        bytes := liveInnerPtrBytes, live := true },
      { allocId := 3, alignLog2 := 3, mutability := .shared,
        bytes := deadInnerPtrBytes, live := true },
      { allocId := 4, alignLog2 := 2, mutability := .shared,
        bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none],
        live := false }
    ],
    nextAllocId := 5 }

/-- Guard `step_v2_aggregate_ordering_tag_valid`: `Rvalue.aggregateOrdering`
rejects invalid discriminant tags (`2`) with `.unsupported` while accepting
`255` (`Less`), `0` (`Equal`), and `1` (`Greater`). -/
theorem refute_step_v2_aggregate_ordering_tag_valid :
    (match evalRvalueV2 [.ordering] [.immediate none] nestedU32Mem .ordering
        (.aggregateOrdering 2) with
     | .error .unsupported => True
     | _ => False) ∧
    (match evalRvalueV2 [.ordering] [.immediate none] nestedU32Mem .ordering
        (.aggregateOrdering 255) with
     | .ok (.ordering .less, _, _) => True
     | _ => False) :=
  ⟨trivial, trivial⟩

/-- A padding-free stand-in for `MemoryId`, a `struct Node` with fields
`tag: u64`, `id: u64`, and `parent: Option<Box<Node>>` (layout id `7`, fields
at `[16, 0, 8]`), closed. -/
noncomputable def sRecTy : MirTy :=
  .recAdt 7 (.struct_ ⟨7, 24, 3, [16, 0, 8]⟩
    [.int .i64 false, .int .i64 false, .option (.box (.recSelf 7))])

/-- The `u8` type. -/
noncomputable def dcU8 : MirTy := .int .i8 false

/-- The `u32` type. -/
noncomputable def dcU32 : MirTy := .int .i32 false

/-- A `u32` scalar value. -/
noncomputable def dcU32Val (n : Nat) : Val :=
  .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩

/-- The live allocation `aid`, aligned to `2^align`, holding `v : ty`. -/
noncomputable def dcAlloc (aid : AllocId) (align : Nat) (ty : MirTy) (v : Val) :
    Allocation := {
  allocId := aid
  alignLog2 := align
  mutability := .mut
  bytes :=
    match encodeValV2 profileV2TargetEndian ty v with
    | .ok bs => bs
    | .error _ => []
}

/-- Allocation 1 is `Some(Box)` owning allocation 2 (a `u8`), 3 is a `None`
`Option<Box<u8>>`, 4 is `Some(7u32)` and 5 a `None` `Option<u32>` (direct
tag), 6 is `Some(true)` (`Option<bool>`, a niche), and 7 is an empty
`Some(Vec<()>)`. -/
noncomputable def dcMem : MemoryState := {
  allocations := [
    dcAlloc 1 3 (.option (.box dcU8))
      (.optionVal (some (.boxPtr ⟨some 2, 0, .isize⟩ none))),
    dcAlloc 2 0 dcU8 (.scalar ⟨.i8, false, BitVec.ofNat 128 9⟩),
    dcAlloc 3 3 (.option (.box dcU8)) (.optionVal none),
    dcAlloc 4 2 (.option dcU32) (.optionVal (some (dcU32Val 7))),
    dcAlloc 5 2 (.option dcU32) (.optionVal none),
    dcAlloc 6 0 (.option .bool) (.optionVal (some (.bool true))),
    dcAlloc 7 3 (.option (.vec .unit))
      (.optionVal (some (.vec ⟨none, 1, .isize⟩ 0 0)))]
  nextAllocId := 8
}

/-- The locals of a body whose `_1 : &Option<Box<u8>>` points at allocation
`aid`. -/
noncomputable def dcRefLocals (aid : AllocId) : List LocalSlot :=
  [.immediate (some .unit), .immediate (some (.ptr ⟨some aid, 0, .isize⟩))]

/-- The local types `[(), &Option<Box<u8>>]`. -/
noncomputable def dcRefTys : List MirTy :=
  [.unit, .ref .shared (.option (.box dcU8))]

/-- Guard `step_v2_downcast_ref_place`: `&((*r) as Some).0` borrows the
payload of the `Option` that `r` points at, and borrowing the payload of a
`None` is `.unsupported`. -/
theorem refute_step_v2_downcast_ref_place :
    evalRefRvalueV2 dcRefTys (dcRefLocals 1) dcMem (.ref .shared (.box dcU8))
        .shared ⟨1, [.deref, .downcast 1, .field 0 (.box dcU8)]⟩ =
      .ok (.ptr ⟨some 1, 0, .isize⟩, dcRefLocals 1, dcMem) ∧
    evalRefRvalueV2 dcRefTys (dcRefLocals 3) dcMem (.ref .shared (.box dcU8))
        .shared ⟨1, [.deref, .downcast 1, .field 0 (.box dcU8)]⟩ =
      .error .unsupported :=
  ⟨rfl, rfl⟩

/-- The locals of a body whose `_1 : Option<u32>` lives in allocation 4. -/
noncomputable def dcIndLocals : List LocalSlot :=
  [.immediate (some .unit), .indirect ⟨4, 0⟩]

/-- Guard `step_v2_downcast_promoted_place`: `&(x as Some).0` of an
in-memory `Option<u32>` local borrows its payload after the tag. -/
theorem refute_step_v2_downcast_promoted_place :
    evalRefRvalueV2 [.unit, .option dcU32] dcIndLocals dcMem (.ref .shared dcU32)
        .shared ⟨1, [.downcast 1, .field 0 dcU32]⟩ =
      .ok (.ptr ⟨some 4, 4, .isize⟩, dcIndLocals, dcMem) :=
  rfl

/-- The local types `[isize, &Option<u32>]`. -/
noncomputable def dcDiscrTys : List MirTy :=
  [.int .isize true, .ref .shared (.option dcU32)]

/-- The locals of a body whose `_1 : &Option<u32>` points at allocation
`aid`. -/
noncomputable def dcDiscrLocals (aid : AllocId) : List LocalSlot :=
  [.immediate none, .immediate (some (.ptr ⟨some aid, 0, .isize⟩))]

/-- Guard `step_v2_discriminant_deref_option`: `discriminant(*r)` of an
`Option` behind a reference is 1 for `Some` and 0 for `None`. -/
theorem refute_step_v2_discriminant_deref_option :
    evalRvalueV2 dcDiscrTys (dcDiscrLocals 4) dcMem (.int .isize true)
        (.discriminant ⟨1, [.deref]⟩) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩, dcDiscrLocals 4, dcMem) ∧
    evalRvalueV2 dcDiscrTys (dcDiscrLocals 5) dcMem (.int .isize true)
        (.discriminant ⟨1, [.deref]⟩) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 0⟩, dcDiscrLocals 5, dcMem) :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_discriminant_local_option_ty`: the destination of an
unprojected immediate `Option` discriminant must be `isize`. -/
theorem refute_step_v2_discriminant_local_option_ty :
    evalRvalueV2 [.option dcU32]
        [.immediate (some (.optionVal (some (dcU32Val 7))))] dcMem
        (.int .i8 true) (.discriminant ⟨0, []⟩) = .error .unsupported :=
  rfl

/-- Guard `step_v2_discriminant_indirect_option_ty`: the destination of an
unprojected in-memory `Option` discriminant must be `isize`. -/
theorem refute_step_v2_discriminant_indirect_option_ty :
    evalRvalueV2 [.option dcU32] [.indirect ⟨4, 0⟩] dcMem (.int .i8 true)
        (.discriminant ⟨0, []⟩) = .error .unsupported :=
  rfl

/-- The unfolded `parent` field type of `sRecTy`. -/
noncomputable def sRecParentTy : MirTy := .option (.box sRecTy)

/-- Locals `_0 : Node`, `_1 _2 : u64`, `_3 : Option<Box<Node>>` (`None`). -/
noncomputable def sRecAggTys : List MirTy :=
  [sRecTy, .int .i64 false, .int .i64 false, sRecParentTy]

/-- The values of `sRecAggTys`, with `_0` uninitialized. -/
noncomputable def sRecAggLocals : List LocalSlot :=
  [.immediate none, .immediate (some (.scalar ⟨.i64, false, 1⟩)),
    .immediate (some (.scalar ⟨.i64, false, 5⟩)),
    .immediate (some (.optionVal none))]

/-- The operands `copy _1, copy _2, copy _3`. -/
noncomputable def sRecAggOps : List Operand :=
  [.copy ⟨1, []⟩, .copy ⟨2, []⟩, .copy ⟨3, []⟩]

/-- Guard `step_v2_rec_aggregate`: a struct aggregate of a recursive struct
builds its value from the fields of the one-step unfolding. -/
theorem refute_step_v2_rec_aggregate :
    evalRvalueV2 sRecAggTys sRecAggLocals emptyMemory sRecTy
        (.aggregateStruct sRecTy sRecAggOps) =
      .ok (.tuple [.scalar ⟨.i64, false, 1⟩, .scalar ⟨.i64, false, 5⟩,
        .optionVal none], sRecAggLocals, emptyMemory) :=
  rfl

/-- Guard `step_v2_rec_aggregate_field_ty`: the operands must have the
unfolded field types. -/
theorem refute_step_v2_rec_aggregate_field_ty :
    evalRvalueV2 sRecAggTys sRecAggLocals emptyMemory sRecTy
        (.aggregateStruct sRecTy [.copy ⟨1, []⟩, .copy ⟨3, []⟩, .copy ⟨2, []⟩]) =
      .error .unsupported :=
  rfl

/-- Guard `step_v2_rec_aggregate_dst`: the destination must have the
recursive struct type. -/
theorem refute_step_v2_rec_aggregate_dst :
    evalRvalueV2 sRecAggTys sRecAggLocals emptyMemory (.int .i64 false)
        (.aggregateStruct sRecTy sRecAggOps) = .error .unsupported :=
  rfl

/-- Guard `step_v2_use_retag_invalid_ref`: `Rvalue.useRetag` re-validates
references and faults with `.undefined` on a `&bool` pointing to invalid byte
`2`. -/
theorem refute_step_v2_use_retag_invalid_ref :
    (match evalRvalueV2
        [.ref .shared .bool, .ref .shared .bool]
        [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
        (v2MemOf v2InvalidBoolAlloc)
        (.ref .shared .bool)
        (.useRetag (.copy ⟨1, []⟩)) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guards `ref_holders_use_fault` and `ref_holders_use_fault_dyn`: the same of
a `&mut &bool` is unsupported if only the inner reference is invalid. A `&dyn`
to freed memory is unsupported only if its vtable says that the value has no
size. -/
theorem refute_use_retag_refs_fault :
    let at_ (aid : AllocId) : Val := .ptr ⟨some aid, 0, .isize⟩
    let slot (target : AllocId) : Allocation := {
      allocId := 2, alignLog2 := 3, mutability := .mut
      bytes := List.replicate 8 (.init 0 (some target)) }
    let mem (target : AllocId) : MemoryState := {
      allocations := [slot target,
        { allocId := 3, alignLog2 := 0, mutability := .mut, bytes := [.init 1] }]
      nextAllocId := 4 }
    let use (ty : MirTy) (v : Val) (target : AllocId) (size : Nat) :=
      evalRvalueV2 [ty, ty] [.immediate none, .immediate (some v)] (mem target)
        ty (.useRetag (.copy ⟨1, []⟩))
        [{ traitId := 1, concreteTy := .array (.int .i8 false) size
           size := size, alignLog2 := 0, methods := [] }]
    let unique : MirTy := .ref .mut (.ref .shared .bool)
    let object := use (.ref .shared (.dynTrait 1)) (.dynPtr ⟨some 9, 0, .isize⟩ 0) 3
    (match use unique (at_ 2) 9 0, use unique (at_ 9) 3 0, object 0, object 1 with
     | .error .unsupported, .error .undefined, .error .unsupported,
         .error .undefined => True
     | _, _, _, _ => False) :=
  trivial

/-- Guard `step_box_as_ref_validity`: `&*b` for a `Box<u8>` whose pointer has
dangling provenance faults with `.undefined`. -/
theorem refute_step_box_as_ref_validity :
    evalCastKindV2 MemoryState.empty (.ref .shared rvU8Ty) (.box rvU8Ty)
        (.boxPtr ⟨some 5, 0, .isize⟩ none) (.ref .shared rvU8Ty) =
      .error .undefined :=
  rfl

/-- Guard `step_box_as_ref_pointee_mismatch`: casting a valid `Box<u8>` to
`&u32` is refused with `.unsupported`. -/
theorem refute_step_box_as_ref_pointee_mismatch :
    evalCastKindV2 (rvMem [rvBuf [rvB 7]]) (.ref .shared rvU32Ty)
        (.box rvU8Ty) (.boxPtr rvBufPtr none) (.ref .shared rvU32Ty) =
      .error .unsupported :=
  rfl

/-- A `u16` value. -/
noncomputable def seU16 (n : Nat) : Val := .scalar ⟨.i16, false, BitVec.ofNat 128 n⟩

/-- A `u32` value. -/
noncomputable def seU32 (n : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩

/-- `enum E { A(u32), B(u16), C(u32) }` with a direct `u16` tag at 0. -/
noncomputable def seETy : MirTy :=
  .adtEnum ⟨1, 8, 2, .isize, true, [0, 1, 2], 0, .i16, false, 0, 2, .direct⟩
    [.struct_ ⟨11, 8, 2, [4]⟩ [.int .i32 false],
     .struct_ ⟨12, 8, 2, [2]⟩ [.int .i16 false],
     .struct_ ⟨13, 8, 2, [4]⟩ [.int .i32 false]]

/-- Allocation 1 holds `E::B(4)`, aligned to 4. -/
noncomputable def seMem : MemoryState := {
  allocations := [dcAlloc 1 2 seETy (.adtVal 1 (.tuple [seU16 4]))]
  nextAllocId := 2
}

/-- The local types `[isize, E, &E]`. -/
noncomputable def seTys : List MirTy :=
  [.int .isize true, seETy, .ref .shared seETy]

/-- Locals whose `_1 : E` holds `v` and whose `_2 : &E` points at
allocation 1. -/
noncomputable def seLocals (v : Option Val) : List LocalSlot :=
  [.immediate none, .immediate v, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]

/-- Guard `step_v2_adt_discriminant_deref`: `discriminant(*r)` reads the
enum `r` points at. -/
theorem refute_step_v2_adt_discriminant_deref :
    evalRvalueV2 seTys (seLocals none) seMem (.int .isize true)
        (.discriminant ⟨2, [.deref]⟩) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩, seLocals none, seMem) :=
  rfl

/-- A `u16` constant operand. -/
noncomputable def seU16Op (n : Nat) : Operand :=
  .constant ⟨.int .i16 false, .scalar (BitVec.ofNat 128 n)⟩

/-- Guards `step_v2_adt_aggregate_fields` and `step_v2_adt_aggregate_dst`:
`E::B(x)` needs a `u16` field and an `E` destination. -/
theorem refute_step_v2_adt_aggregate :
    evalRvalueV2 seTys (seLocals none) seMem seETy
        (.aggregateAdtEnum seETy 1 [seU16Op 4]) =
      .ok (.adtVal 1 (.tuple [seU16 4]), seLocals none, seMem) ∧
    evalRvalueV2 seTys (seLocals none) seMem seETy
        (.aggregateAdtEnum seETy 0 [seU16Op 4]) = .error .unsupported ∧
    evalRvalueV2 seTys (seLocals none) seMem (.int .i16 false)
        (.aggregateAdtEnum seETy 1 [seU16Op 4]) = .error .unsupported :=
  ⟨rfl, rfl, rfl⟩

/-- The local types `[isize, E, &mut E]` and `[isize, E, *mut E]`. -/
noncomputable def seMutTys (raw : Bool) : List MirTy :=
  [.int .isize true, seETy, if raw then .rawPtr .mut seETy else .ref .mut seETy]

/-- Locals whose `_1 : E` holds `E::B(4)` and whose `_2` points at
allocation 1. -/
noncomputable def seMutLocals : List LocalSlot :=
  [.immediate none, .immediate (some (.adtVal 1 (.tuple [seU16 4]))),
   .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]

/-- The place `(*_2 as B).0`. -/
noncomputable def seMutPlace : Place :=
  ⟨2, [.deref, .downcast 1, .field 0 (.int .i16 false)]⟩

/-- Guards `step_v2_adt_mut_downcast_raw` and `step_v2_adt_mut_downcast_kind`:
`&raw mut` of a payload enum variant's field is refused, while `&mut` of a
field of the variant a `.direct` enum holds, outside its tag, and `&` of the
same field are the address of the field, and `&mut` of a field of a variant
it does not hold is `.unsupported`. -/
theorem refute_step_v2_adt_mut_downcast :
    evalRefRvalueV2 (seMutTys false) seMutLocals seMem
        (.ref .mut (.int .i16 false)) .mut seMutPlace =
      .ok (.ptr ⟨some 1, 2, .isize⟩, seMutLocals, seMem) ∧
    evalRefRvalueV2 (seMutTys false) seMutLocals seMem
        (.ref .mut (.int .i32 false)) .mut
        ⟨2, [.deref, .downcast 0, .field 0 (.int .i32 false)]⟩ =
      .error .unsupported ∧
    evalAddressOfRvalueV2 (seMutTys true) seMutLocals seMem
        (.rawPtr .mut (.int .i16 false)) .mut seMutPlace = .error .unsupported ∧
    evalRefRvalueV2 (seMutTys false) seMutLocals seMem
        (.ref .shared (.int .i16 false)) .shared seMutPlace =
      .ok (.ptr ⟨some 1, 2, .isize⟩, seMutLocals, seMem) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `Option<E>` as a payload enum: `None` is the niche `3` of `E`'s tag. -/
noncomputable def seOptTy : MirTy :=
  .adtEnum ⟨2, 8, 2, .isize, true, [0, 1], 0, .i16, false, 0, 3,
    .niche 1 0 0 3⟩
    [.struct_ ⟨21, 8, 2, []⟩ [], .struct_ ⟨22, 8, 2, [0]⟩ [seETy]]

/-- Allocation 1 holds `Some(E::B(4))` and allocation 2 holds `None`. -/
noncomputable def seOptMem : MemoryState := {
  allocations := [
    dcAlloc 1 2 seOptTy (.adtVal 1 (.tuple [.adtVal 1 (.tuple [seU16 4])])),
    dcAlloc 2 2 seOptTy (.adtVal 0 (.tuple []))]
  nextAllocId := 3
}

/-- The local types `[isize, Option<E>, &mut Option<E>]`. -/
noncomputable def seOptMutTys : List MirTy :=
  [.int .isize true, seOptTy, .ref .mut seOptTy]

/-- Locals whose `_2 : &mut Option<E>` points at allocation 1. -/
noncomputable def seOptMutLocals : List LocalSlot :=
  [.immediate none, .immediate none,
   .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]

/-- Guard `step_v2_adt_mut_downcast_ref`: `&mut` of the payload of a niche
enum, which overlaps the niche, is refused even when the enum holds that
variant. -/
theorem refute_step_v2_adt_mut_downcast_ref :
    evalRefRvalueV2 seOptMutTys seOptMutLocals seOptMem (.ref .mut seETy) .mut
        ⟨2, [.deref, .downcast 1, .field 0 seETy]⟩ = .error .unsupported :=
  rfl

/-- `enum N { A(u16), B(u32) }` with a `u16` niche at 0 in `A`'s field, so `B`
is tagged and its field, at 4, lies outside the tag. -/
noncomputable def seNicheTy : MirTy :=
  .adtEnum ⟨3, 8, 2, .isize, true, [0, 1], 0, .i16, false, 0, 3,
    .niche 0 1 1 3⟩
    [.struct_ ⟨31, 8, 2, [0]⟩ [.int .i16 false],
     .struct_ ⟨32, 8, 2, [4]⟩ [.int .i32 false]]

/-- A `.direct` enum whose one variant's `u32` field overlaps its `u16` tag,
which `adtVariantWfV2` rejects. -/
noncomputable def seBadTy : MirTy :=
  .adtEnum ⟨4, 8, 2, .isize, true, [0], 0, .i16, false, 0, 0, .direct⟩
    [.struct_ ⟨41, 8, 2, [0]⟩ [.int .i32 false]]

/-- A `.direct` enum whose one variant holds an `N` at 8, outside its tag. -/
noncomputable def seOuterTy : MirTy :=
  .adtEnum ⟨5, 16, 2, .isize, true, [0], 0, .i16, false, 0, 0, .direct⟩
    [.struct_ ⟨51, 16, 2, [8]⟩ [seNicheTy]]

/-- Guards `step_v2_ref_mut_downcast_direct_only`,
`step_v2_ref_mut_downcast_off_tag`, `step_v2_ref_mut_downcast_field_ty`,
`step_v2_ref_mut_downcast_kind`, and `step_v2_ref_mut_downcast_nested`: a
mutable reference through a downcast may change the variant unless every
downcast is of a `.direct` enum and is followed by a field of the recorded
type outside the tag. So a niche enum's tagged field, a field overlapping a
tag, a field at the wrong type, a bare downcast, and a niche enum inside a
`.direct` enum's field are all flagged, while `E`'s `B.0` is not. -/
theorem refute_step_v2_ref_mut_downcast :
    projsDowncastMutUnsafeV2 (.ref .mut seNicheTy)
        [.deref, .downcast 1, .field 0 (.int .i32 false)] = true ∧
    projsDowncastMutUnsafeV2 (.ref .mut seBadTy)
        [.deref, .downcast 0, .field 0 (.int .i32 false)] = true ∧
    projsDowncastMutUnsafeV2 (.ref .mut seETy)
        [.deref, .downcast 1, .field 0 (.int .i32 false)] = true ∧
    projsDowncastMutUnsafeV2 (.ref .mut seETy) [.deref, .downcast 1] = true ∧
    projsDowncastMutUnsafeV2 (.ref .mut seOuterTy)
        [.deref, .downcast 0, .field 0 seNicheTy, .downcast 1,
          .field 0 (.int .i32 false)] = true ∧
    projsDowncastMutUnsafeV2 (.ref .mut seETy)
        [.deref, .downcast 1, .field 0 (.int .i16 false)] = false ∧
    projsDowncastMutUnsafeV2 (.ref .mut seOuterTy)
        [.deref, .downcast 0, .field 0 seNicheTy] = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A `u8` value. -/
noncomputable def srU8 (n : Nat) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩

/-- The definition of `enum T { Leaf(u8), Node(Box<T>) }` with layout id 5, a
direct `u8` tag at 0, and back edge `.recSelf i`. -/
noncomputable def srDefn (i : Nat) : MirTy :=
  .adtEnum ⟨5, 16, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨51, 16, 3, [1]⟩ [.int .i8 false],
     .struct_ ⟨52, 16, 3, [8]⟩ [.box (.recSelf i)]]

/-- The closed recursive payload enum `T`. -/
noncomputable def srTy : MirTy := .recAdt 5 (srDefn 5)

/-- Allocation 1 holds `T::Leaf(7)`, aligned to 8. -/
noncomputable def srMem : MemoryState := {
  allocations := [dcAlloc 1 3 srTy (.adtVal 0 (.tuple [srU8 7]))]
  nextAllocId := 2
}

/-- The local types `[isize, T, &T]`. -/
noncomputable def srTys : List MirTy := [.int .isize true, srTy, .ref .shared srTy]

/-- Locals whose `_1 : T` holds `v` and whose `_2 : &T` points at
allocation 1. -/
noncomputable def srLocals (v : Option Val) : List LocalSlot :=
  [.immediate none, .immediate v, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]

/-- Locals whose `_1 : T` lives in allocation 1. -/
noncomputable def srIndLocals : List LocalSlot :=
  [.immediate none, .indirect ⟨1, 0⟩, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]

/-- Guards `step_v2_adt_rec_discriminant`,
`step_v2_adt_rec_discriminant_deref`, and
`step_v2_adt_rec_discriminant_indirect`: `discriminant(x)` of an immediate
or in-memory local and `discriminant(*r)` of a recursive payload enum are
the held variant's discriminant. -/
theorem refute_step_v2_adt_rec_discriminant :
    evalRvalueV2 srTys (srLocals (some (.adtVal 0 (.tuple [srU8 7])))) srMem
        (.int .isize true) (.discriminant ⟨1, []⟩) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 0⟩,
        srLocals (some (.adtVal 0 (.tuple [srU8 7]))), srMem) ∧
    evalRvalueV2 srTys (srLocals none) srMem (.int .isize true)
        (.discriminant ⟨2, [.deref]⟩) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 0⟩, srLocals none, srMem) ∧
    evalRvalueV2 srTys srIndLocals srMem (.int .isize true)
        (.discriminant ⟨1, []⟩) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 0⟩, srIndLocals, srMem) :=
  ⟨rfl, rfl, rfl⟩

/-- `enum E { A(bool, u16), B(u16), C(u8, !) }` with a direct `u8` tag at 0. The
payload fields are at bytes 1 and 2. -/
private noncomputable def upEnumTy : MirTy :=
  .adtEnum ⟨301, 4, 1, .i8, false, [0, 1, 2], 0, .i8, false, 0, 2, .direct⟩
    [.struct_ ⟨302, 4, 1, [1, 2]⟩ [.bool, .int .i16 false],
     .struct_ ⟨303, 4, 1, [2]⟩ [.int .i16 false],
     .struct_ ⟨304, 4, 1, [1, 4]⟩ [.int .i8 false, .never]]

/-- `union U { raw: [u8; 4], e: E }`. -/
private noncomputable def upUnionTy : MirTy :=
  .union_ ⟨305, 4, 1, [0, 0]⟩ [.array (.int .i8 false) 4, upEnumTy]

/-- `union V { raw: [u8; 8], holder: Holder }`, where `Holder` is
`#[repr(C)] struct Holder { head: [u8; 4], e: E }`. So `e` is at byte 4. -/
private noncomputable def upHolderTy : MirTy :=
  .union_ ⟨306, 8, 1, [0, 0]⟩
    [.array (.int .i8 false) 8,
     .struct_ ⟨307, 8, 1, [0, 4]⟩ [.array (.int .i8 false) 4, upEnumTy]]

/-- The place of `e` in a `V`. -/
private noncomputable def upHolderEnum : List ProjectionElem :=
  [.field 1 (.struct_ ⟨307, 8, 1, [0, 4]⟩
    [.array (.int .i8 false) 4, upEnumTy]), .field 1 upEnumTy]

/-- Guards `step_v2_union_discriminant`, `step_v2_union_discriminant_offset`,
and `tb_union_discriminant`: the discriminant of an enum in a union is the one
of its tag, also if the payload has no value or the enum is not at the start of
the union. A tag that names no variant is `.undefined`. -/
theorem refute_step_v2_union_discriminant :
    let locals (tag : UInt8) : List LocalSlot :=
      [.immediate none, .immediate (some (.bytes
        [.init tag none, .uninit, .init 5 none, .init 0 none]))]
    let place : Place := ⟨1, [.field 1 upEnumTy]⟩
    let mem : MemoryState := { nextAllocId := 1, allocations := [] }
    let st : StateTb :=
      { frames := [], nextFrameId := 1, nextTag := 1
        tbState := { frames := [], allocTrees := [] }
        memTags := [], allocRootTags := [], mem := mem }
    evalRvalueV2 [.unit, upUnionTy] (locals 0) mem (.int .i8 false)
        (.discriminant place) = .ok (srU8 0, locals 0, mem) ∧
    evalRvalueV2 [.unit, upUnionTy] (locals 3) mem (.int .i8 false)
        (.discriminant place) = .error .undefined ∧
    readUnionDiscriminantV2 upHolderTy
        (.bytes [.init 1 none, .uninit, .uninit, .uninit,
          .init 0 none, .uninit, .init 5 none, .init 0 none])
        upHolderEnum (.int .i8 false) = .ok (some (srU8 0)) ∧
    evalRvalueTb { localFacts := [] } none [.unit, upUnionTy] (locals 0)
        [.none, .none] st (.int .i8 false) (.discriminant place) =
      .ok (srU8 0, .none, locals 0, [.none, .none], st) ∧
    evalRvalueTb { localFacts := [] } none [.unit, upUnionTy] (locals 3)
        [.none, .none] st (.int .i8 false) (.discriminant place) =
      .error .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A `u8` constant operand. -/
noncomputable def srU8Op (n : Nat) : Operand :=
  .constant ⟨.int .i8 false, .scalar (BitVec.ofNat 128 n)⟩

/-- Guard `step_v2_adt_rec_aggregate`: `T::Leaf(7)` builds variant 0 of the
recursive payload enum. -/
theorem refute_step_v2_adt_rec_aggregate :
    evalRvalueV2 srTys (srLocals none) srMem srTy
        (.aggregateAdtEnum srTy 0 [srU8Op 7]) =
      .ok (.adtVal 0 (.tuple [srU8 7]), srLocals none, srMem) :=
  rfl

/-- Plain-data payload enum `{ A(u8), B(u8, u8) }` with direct `u8` tag:
variant 0 has one `u8` field; variant 1 has two `u8` fields. -/
private noncomputable def dmPlainEnumTy : MirTy :=
  .adtEnum ⟨61, 4, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨62, 4, 0, [1]⟩ [.int .i8 false],
     .struct_ ⟨63, 4, 0, [1, 2]⟩ [.int .i8 false, .int .i8 false]]

/-- Heap-owning payload enum `{ Empty, Owned(Box<u8>) }` with direct `u8` tag
(size 16, align 8, payload at offset 8). -/
private noncomputable def dmHeapEnumTy : MirTy :=
  .adtEnum ⟨64, 16, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨65, 16, 3, []⟩ [],
     .struct_ ⟨66, 16, 3, [8]⟩ [.box (.int .i8 false)]]

/-- Fieldless enum `#[repr(u8)] enum ReprU8 { A = 10, B = 20 }`. -/
private noncomputable def reprU8EnumTy : EnumTy := {
  id := 1
  discrWidth := .i8
  discrSigned := false
  tagRepr := .scalar .i8 false
  discriminants := [10, 20]
}

/-- Zero-sized single-variant payload enum `enum Zst { A(()) }` for
`ConstLit.zeroSized` guards. -/
noncomputable def zstAdtEnumTy : MirTy :=
  .adtEnum ⟨97, 0, 0, .isize, true, [0], 0, .i8, false, 0, 0, .single⟩
    [.struct_ ⟨98, 0, 0, [0]⟩ [.unit]]

/-- Guard `step_v2_zero_sized_adt_enum`: `evalOperandToSlotV2` decodes
non-heap `.adtEnum` `.rodataBytes` and `.zeroSized` constants, while rejecting
an active heap-owning variant of a `.adtEnum` `.rodataBytes` constant as
`.unsupported`. -/
theorem refute_step_v2_adt_enum_consts :
    (evalOperandToSlotV2 [.unit] [.immediate none] MemoryState.empty
        (.constant ⟨dmPlainEnumTy,
          .rodataBytes [.init 0, .init 7, .uninit, .uninit]⟩)).map (·.2.1) =
      .ok (some (.adtVal 0 (.tuple [srU8 7]))) ∧
    evalOperandToSlotV2 [.unit] [.immediate none] MemoryState.empty
        (.constant ⟨dmHeapEnumTy,
          .rodataBytes ([.init 1] ++ List.replicate 15 (.init 0))⟩) =
      .error .unsupported ∧
    (evalOperandToSlotV2 [.unit] [.immediate none] MemoryState.empty
        (.constant ⟨zstAdtEnumTy, .zeroSized⟩)).map (·.2.1) =
      .ok (some (.adtVal 0 (.tuple [.unit]))) :=
  ⟨rfl, rfl, rfl⟩

/-- `reprU8EnumTy` with both variants at discriminant `10`, which
`enumAdmitted` rejects. -/
noncomputable def dupDiscrEnumTy : EnumTy :=
  { reprU8EnumTy with discriminants := [10, 10] }

/-- Guards `step_v2_fieldless_enum_aggregate_{fields,dst,admitted,variant}`:
variant `1` of a fieldless enum is `Val.enumVal ety 1`, while an operand,
another destination type, an unadmitted enum, or an out-of-range variant is
unsupported. -/
theorem refute_step_v2_fieldless_enum_aggregate :
    evalRvalueV2 [] [] MemoryState.empty (.enum reprU8EnumTy)
        (.aggregateAdtEnum (.enum reprU8EnumTy) 1 []) =
      .ok (.enumVal reprU8EnumTy 1, [], MemoryState.empty) ∧
    evalRvalueV2 [] [] MemoryState.empty (.enum reprU8EnumTy)
        (.aggregateAdtEnum (.enum reprU8EnumTy) 1 [seU16Op 4]) =
      .error .unsupported ∧
    evalRvalueV2 [] [] MemoryState.empty (.int .i8 false)
        (.aggregateAdtEnum (.enum reprU8EnumTy) 1 []) = .error .unsupported ∧
    evalRvalueV2 [] [] MemoryState.empty (.enum dupDiscrEnumTy)
        (.aggregateAdtEnum (.enum dupDiscrEnumTy) 1 []) = .error .unsupported ∧
    evalRvalueV2 [] [] MemoryState.empty (.enum reprU8EnumTy)
        (.aggregateAdtEnum (.enum reprU8EnumTy) 2 []) = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `enum O { None, Some(Option<u8>, u8) }` with tag valid range
`0 ..= validEnd`: the untagged `Some`'s first field, a niche-free
`Option<u8>` at 0, holds `O`'s `u8` tag (`0` or `1`), and `None` is the niche
`start`; its second field, a `u8` at 2, lies outside the tag. -/
noncomputable def nfTy (start validEnd : Nat) : MirTy :=
  .adtEnum ⟨6, 3, 0, .isize, true, [0, 1], 0, .i8, false, 0, validEnd,
    .niche 1 0 0 start⟩
    [.struct_ ⟨61, 3, 0, []⟩ [],
     .struct_ ⟨62, 3, 0, [0, 2]⟩ [.option (.int .i8 false), .int .i8 false]]

/-- `Option<u8>`. -/
noncomputable def nfOptU8 : MirTy := .option (.int .i8 false)

/-- `struct W { v: Vec<u8> }`. -/
noncomputable def nfVecW : MirTy :=
  .struct_ ⟨73, 24, 3, [0]⟩ [.vec (.int .i8 false)]

/-- `Option<W>` as `rustc` lays it out: `None` is the niche `u64::MAX` of
the capacity word at 0, whose valid range is `0 ..= isize::MAX`. -/
noncomputable def nfVecTy : MirTy :=
  .adtEnum ⟨7, 24, 3, .isize, true, [0, 1], 0, .i64, false,
    18446744073709551615, 9223372036854775807,
    .niche 1 0 0 18446744073709551615⟩
    [.struct_ ⟨71, 24, 3, []⟩ [], .struct_ ⟨72, 24, 3, [0]⟩ [nfVecW]]

/-- A struct of size 3 whose one `u8` field is at 1, leaving byte 0 as
padding. -/
noncomputable def nfPadS : MirTy := .struct_ ⟨83, 3, 0, [1]⟩ [.int .i8 false]

/-- `Option<P>` for `P = nfPadS`, with `O`'s tag at 0, in `P`'s padding. -/
noncomputable def nfPadTy : MirTy :=
  .adtEnum ⟨8, 3, 0, .isize, true, [0, 1], 0, .i8, false, 0, 2,
    .niche 1 0 0 2⟩
    [.struct_ ⟨81, 3, 0, []⟩ [], .struct_ ⟨82, 3, 0, [0]⟩ [nfPadS]]

/-- `struct R<'a> { r: &'a bool }`. -/
noncomputable def nfRefR : MirTy := .struct_ ⟨93, 8, 3, [0]⟩ [.ref .shared .bool]

/-- `Option<R>`, whose `None` is the address `start` instead of a reference. -/
noncomputable def nfRefTy (start : Nat) : MirTy :=
  .adtEnum ⟨9, 8, 3, .isize, true, [0, 1], 0, .i64, false, 0,
    18446744073709551615, .niche 1 0 0 start⟩
    [.struct_ ⟨91, 8, 3, []⟩ [], .struct_ ⟨92, 8, 3, [0]⟩ [nfRefR]]

/-- Guards `step_v2_ref_mut_niche_untagged_only`,
`step_v2_ref_mut_niche_field_ty`, `step_v2_ref_mut_niche_off_tag`,
`step_v2_ref_mut_niche_ranges`, `step_v2_ref_mut_niche_option_tag`,
`step_v2_ref_mut_niche_vec_cap`, `step_v2_ref_mut_niche_ref_address`,
`step_v2_ref_mut_niche_padding`, and `step_v2_ref_mut_niche_valid_range`: a
field of a niche enum's untagged variant may be borrowed mutably when it lies
outside the tag, or when every value its valid values leave at the tag decodes
as that variant (the tag of a niche-free `Option<u8>`, a `Vec`'s capacity, any
address of a reference but null). A tagged variant's field, a field at the wrong
type, a field whose values reach the niche or leave the tag's valid range, and a
tag in a field's padding are refused. -/
theorem refute_step_v2_ref_mut_niche_field :
    adtNicheFieldUntaggedV2 (nfTy 2 2) 1 0 nfOptU8 = true ∧
    adtNicheFieldUntaggedV2 (nfTy 2 2) 1 1 (.int .i8 false) = true ∧
    adtNicheFieldUntaggedV2 nfVecTy 1 0 nfVecW = true ∧
    adtNicheFieldUntaggedV2 (nfRefTy 0) 1 0 nfRefR = true ∧
    adtNicheFieldUntaggedV2 (nfRefTy 1) 1 0 nfRefR = false ∧
    adtNicheFieldUntaggedV2 seNicheTy 1 0 (.int .i32 false) = false ∧
    adtNicheFieldUntaggedV2 (nfTy 2 2) 1 1 nfOptU8 = false ∧
    adtNicheFieldUntaggedV2 (nfTy 1 2) 1 0 nfOptU8 = false ∧
    adtNicheFieldUntaggedV2 (nfTy 2 0) 1 0 nfOptU8 = false ∧
    adtNicheFieldUntaggedV2 nfPadTy 1 0 nfPadS = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `O::Some(Some(5), 7)`. -/
noncomputable def nfVal : Val :=
  .adtVal 1 (.tuple [.optionVal (some (srU8 5)), srU8 7])

/-- Allocation 1 holds `O::Some(Some(5), 7)` and allocation 2 `O::None`. -/
noncomputable def nfMem : MemoryState := {
  allocations := [
    dcAlloc 1 0 (nfTy 2 2) nfVal,
    dcAlloc 2 0 (nfTy 2 2) (.adtVal 0 (.tuple []))]
  nextAllocId := 3
}

/-- The local types `[isize, O, &mut O]`. -/
noncomputable def nfTys : List MirTy :=
  [.int .isize true, nfTy 2 2, .ref .mut (nfTy 2 2)]

/-- Locals whose `_2 : &mut O` points at allocation `aid`. -/
noncomputable def nfLocals (aid : AllocId) : List LocalSlot :=
  [.immediate none, .immediate none,
   .immediate (some (.ptr ⟨some aid, 0, .isize⟩))]

/-- Guard `step_v2_ref_mut_niche_admitted`: `&mut (*_2 as Some).0`, whose
`Option<u8>` holds `O`'s tag, and `&mut (*_2 as Some).1` are the addresses
of the fields when `*_2` holds `Some`, and `&mut (*_2 as Some).0` is
`.unsupported` when `*_2` holds `None`. -/
theorem refute_step_v2_ref_mut_niche_admitted :
    evalRefRvalueV2 nfTys (nfLocals 1) nfMem (.ref .mut nfOptU8) .mut
        ⟨2, [.deref, .downcast 1, .field 0 nfOptU8]⟩ =
      .ok (.ptr ⟨some 1, 0, .isize⟩, nfLocals 1, nfMem) ∧
    evalRefRvalueV2 nfTys (nfLocals 1) nfMem (.ref .mut (.int .i8 false)) .mut
        ⟨2, [.deref, .downcast 1, .field 1 (.int .i8 false)]⟩ =
      .ok (.ptr ⟨some 1, 2, .isize⟩, nfLocals 1, nfMem) ∧
    evalRefRvalueV2 nfTys (nfLocals 2) nfMem (.ref .mut nfOptU8) .mut
        ⟨2, [.deref, .downcast 1, .field 0 nfOptU8]⟩ = .error .unsupported :=
  ⟨rfl, rfl, rfl⟩

/-! ### Discriminant-only moved immediate enums (`LocalSlot.movedEnumDiscr`) -/

/-- Minimal 2-variant direct-tag payload enum `Result<u32, u8>` with
discriminants `0` (`Ok`) and `1` (`Err`). -/
private noncomputable def rvMedAdtTy : MirTy :=
  .adtEnum ⟨91, 8, 2, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨910, 8, 2, [4]⟩ [.int .i32 false],
     .struct_ ⟨911, 8, 2, [4]⟩ [.int .i8 false]]

/-- Minimal `Option<u32>` type for downcast-move discriminant tests. -/
private noncomputable def rvMedOptTy : MirTy := .option (.int .i32 false)

/-- Local list `[isize, Option<u32>, Result<u32, u8>]`. -/
private noncomputable def rvMedBodyLocals : List MirTy :=
  [.int .isize true, rvMedOptTy, rvMedAdtTy]

/-- Slots with `_1 = .movedEnumDiscr 1` and `_2 = .movedEnumDiscr 0`. -/
private noncomputable def rvMedMovedLocals : List LocalSlot :=
  [.immediate none, .movedEnumDiscr 1, .movedEnumDiscr 0]

/-- Canary: subsequent drop-elaboration `Rvalue.discriminant` reads on
`.movedEnumDiscr vi` return the original variant's discriminant (`1isize` for
`Some`, `0isize` for `Ok`, `1isize` for `Err`). -/
theorem canary_step_v2_moved_enum_discr_reads :
    evalRvalueV2 rvMedBodyLocals rvMedMovedLocals MemoryState.empty
        (.int .isize true) (.discriminant ⟨1, []⟩) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩,
        rvMedMovedLocals, MemoryState.empty) ∧
    evalRvalueV2 rvMedBodyLocals rvMedMovedLocals MemoryState.empty
        (.int .isize true) (.discriminant ⟨2, []⟩) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 0⟩,
        rvMedMovedLocals, MemoryState.empty) ∧
    evalRvalueV2 rvMedBodyLocals
        [.immediate none, .movedEnumDiscr 1, .movedEnumDiscr 1]
        MemoryState.empty (.int .isize true) (.discriminant ⟨2, []⟩) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩,
        [.immediate none, .movedEnumDiscr 1, .movedEnumDiscr 1],
        MemoryState.empty) :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `step_v2_moved_enum_discr_option_checks` and
`step_v2_moved_enum_discr_adt_ty_check`: reading `discriminant` of a
`.movedEnumDiscr` slot rejects out-of-range variant indices and mismatched
destination types with `.unsupported`. -/
theorem refute_step_v2_moved_enum_discr_checks :
    evalRvalueV2 rvMedBodyLocals
        [.immediate none, .movedEnumDiscr 2, .movedEnumDiscr 0]
        MemoryState.empty (.int .isize true) (.discriminant ⟨1, []⟩) =
      .error .unsupported ∧
    evalRvalueV2 rvMedBodyLocals rvMedMovedLocals MemoryState.empty
        (.int .i8 false) (.discriminant ⟨1, []⟩) =
      .error .unsupported ∧
    evalRvalueV2 rvMedBodyLocals
        [.immediate none, .movedEnumDiscr 1, .movedEnumDiscr 9]
        MemoryState.empty (.int .isize true) (.discriminant ⟨2, []⟩) =
      .error .unsupported ∧
    evalRvalueV2 rvMedBodyLocals rvMedMovedLocals MemoryState.empty
        (.int .i8 false) (.discriminant ⟨2, []⟩) =
      .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Canary: a heap-free non-recursive payload enum constant whose active
variant holds an `Option<u32>` (`Result<Option<u32>, ()>::Ok(Some(5))`) is
admitted by `rodataAdtVariantDataOkV2` and decodes cleanly through
`evalOperandToSlotV2`. -/
theorem canary_rodata_adt_option_field_admitted_decode :
    let resOptTy : MirTy :=
      .adtEnum
        ⟨920, 12, 2, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
        [.struct_ ⟨921, 12, 2, [4]⟩ [.option (.int .i32 false)],
         .struct_ ⟨922, 12, 2, []⟩ []]
    (match evalOperandToSlotV2 [.unit] [.immediate none] MemoryState.empty
        (.constant ⟨resOptTy,
          .rodataBytes
            [.init 0, .uninit, .uninit, .uninit,
             .init 1, .init 0, .init 0, .init 0,
             .init 5, .init 0, .init 0, .init 0]⟩) with
     | .ok (_, some (.adtVal 0 (.tuple [.optionVal (some (.scalar sv))])), _, _) =>
       sv.bits = BitVec.ofNat 128 5
     | _ => False) :=
  rfl

/-- Guards `step_v2_place_addr_raw_no_ptr_or_heap_local`,
`step_v2_place_addr_raw_deref_no_ptr_or_heap_pointee`, and
`step_v2_address_of_local_no_ptr_or_heap`: taking `&raw const v.head` (the
promotion step of `leak_ptr_as_zero`, `leak_ptr_via_deref`, and
`leak_ptr_byte_by_byte`), `&raw const v`, or `&raw const (*pv).head` on a
pointer-bearing struct `#[repr(C)] struct View { head: usize, p: *const u8 }`
all fail closed with `.error .unsupported`, while `&ref_view.head` (reference
borrow with `viaRef = true`) and `&raw const pair.a` on plain data remain
admitted. -/
theorem refute_step_v2_raw_address_of_ptr_struct_leak :
    let usizeTy : MirTy := .int .isize false
    let u8Ty : MirTy := .int .i8 false
    let ptrU8Ty : MirTy := .rawPtr .shared u8Ty
    let viewTy : MirTy :=
      .struct_ ⟨940, 16, 3, [0, 8]⟩ [usizeTy, ptrU8Ty]
    let pairTy : MirTy :=
      .struct_ ⟨941, 16, 3, [0, 8]⟩ [usizeTy, usizeTy]
    let viewVal : Val :=
      .tuple [.scalar ⟨.isize, false, BitVec.ofNat 128 7⟩,
        .ptr ⟨some 1, 0, .isize⟩]
    let pairVal : Val :=
      .tuple [.scalar ⟨.isize, false, BitVec.ofNat 128 7⟩,
        .scalar ⟨.isize, false, BitVec.ofNat 128 9⟩]
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init 42 none], live := true },
            { allocId := 2, alignLog2 := 3, mutability := .mut,
              bytes :=
                [ .init 7 none, .init 0 none, .init 0 none, .init 0 none,
                  .init 0 none, .init 0 none, .init 0 none, .init 0 none ] ++
                List.replicate 8 (.init 0 (some 1)),
              live := true } ],
        nextAllocId := 3 }
    let locals : List MirTy :=
      [.unit, viewTy, .rawPtr .shared viewTy, pairTy]
    let slots : List LocalSlot :=
      [ .immediate none,
        .immediate (some viewVal),
        .immediate (some (.ptr ⟨some 2, 0, .isize⟩)),
        .immediate (some pairVal) ]
    evalAddressOfRvalueV2 locals slots mem (.rawPtr .shared usizeTy) .shared
        ⟨1, [.field 0 usizeTy]⟩ = .error .unsupported ∧
    evalAddressOfRvalueV2 locals slots mem (.rawPtr .shared viewTy) .shared
        ⟨1, []⟩ = .error .unsupported ∧
    evalAddressOfRvalueV2 locals slots mem (.rawPtr .shared usizeTy) .shared
        ⟨2, [.deref, .field 0 usizeTy]⟩ = .error .unsupported ∧
    (match evalAddressOfRvalueV2 locals slots mem (.rawPtr .shared usizeTy) .shared
        ⟨3, [.field 0 usizeTy]⟩ with
     | .ok (.ptr p, _, _) => p.allocId = some 3 ∧ p.offsetBytes = 0
     | _ => False) :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩⟩

/-- Guard `step_v2_ptr_cast_slice_unsized_elem`: `evalPtrToPtrCastV2` rejects
unsized slice element types (`.str`) on wide-to-wide slice casts. -/
theorem refute_step_v2_ptr_cast_slice_unsized_elem :
    (match evalPtrToPtrCastV2 (.rawPtr .shared (.slice .str))
        (.slicePtr ⟨some 1, 0, .isize⟩ 2)
        (.rawPtr .shared (.slice (.int .i8 false))) with
     | .error .unsupported => True
     | _ => False) ∧
    (match evalPtrToPtrCastV2 (.rawPtr .shared (.slice (.int .i8 false)))
        (.slicePtr ⟨some 1, 0, .isize⟩ 2)
        (.rawPtr .shared (.slice .str)) with
     | .error .unsupported => True
     | _ => False) :=
  ⟨trivial, trivial⟩

/-- Guard `step_v2_offset_rhs_int_ty`: `evalRvalueV2 .offset` rejects a
`NonZero<usize>` RHS even though its runtime value is a `.scalar` of width
`.isize`. -/
theorem refute_step_v2_offset_rhs_int_ty :
    (match evalRvalueV2
        [.rawPtr .shared (.int .i8 false), .rawPtr .shared (.int .i8 false),
          .nonZero .isize false]
        [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
          .immediate (some (v2UsizeVal 1))]
        { allocations := [{
            allocId := 1
            alignLog2 := 0
            mutability := .mut
            bytes := [.init 0 none, .init 0 none]
            live := true
          }], nextAllocId := 2 }
        (.rawPtr .shared (.int .i8 false))
        (.binaryOp .offset (.copy { localId := 1, projection := [] })
          (.copy { localId := 2, projection := [] })) with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_bits_transmute_same_width`: `CastKind::Transmute` refuses
size-mismatched plain-data pairs (`u64` to `f32`) and pointer-to-integer
pairs (`*const u8` to `usize`), while `u32` to `f32` reinterprets a signaling
NaN bit pattern exactly. -/
theorem refute_step_v2_bits_transmute_same_width :
    isBitsTransmutePairV2 (.int .i64 false) (.float .f32) = false ∧
    isBitsTransmutePairV2 (.rawPtr .shared (.int .i8 false)) (.int .isize false) = false ∧
    evalBitsTransmuteV2 (.int .i32 false)
        (.scalar ⟨.i32, false, BitVec.ofNat 128 0x7f800001⟩) (.float .f32) =
      .ok (.scalar ⟨.i32, false, BitVec.ofNat 128 0x7f800001⟩) :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `step_v2_transmute_raw_ptr_const_to_mut`: `CastKind::Transmute`
refuses `*const u8` to `*mut u8` mutability upgrades. -/
theorem refute_step_v2_transmute_raw_ptr_const_to_mut :
    isRawPtrTransmutePairV2 (.rawPtr .shared (.int .i8 false))
        (.rawPtr .mut (.int .i8 false)) = false ∧
    (match evalBitsTransmuteV2 (.rawPtr .shared (.int .i8 false))
        (.ptr ⟨some 1, 0, .isize⟩) (.rawPtr .mut (.int .i8 false)) with
     | .error .unsupported => True
     | _ => False) :=
  ⟨rfl, trivial⟩

/-- Guard `step_v2_transmute_shared_ref_same_size`: `isSharedRefTransmutePairV2`
refuses thin shared-reference transmutes across different pointee sizes and
refuses mutable-reference transmutes. -/
theorem refute_step_v2_transmute_shared_ref_same_size :
    isSharedRefTransmutePairV2 (.ref .shared (.int .i8 false))
        (.ref .shared (.int .i16 false)) = false ∧
    isSharedRefTransmutePairV2 (.ref .mut (.int .i32 false))
        (.ref .mut (.array (.int .i8 false) 4)) = false :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_transmute_makes_bad_str`: safe code may assume that a
`&str` is UTF-8, so a `&[u8]` with the byte 0xFF cannot become one. A `&str`
that has it already can stay one. -/
theorem refute_step_v2_transmute_makes_bad_str :
    let transmute (pointee : MirTy) :=
      evalTransmuteV2 (rvMem [rvBuf [rvB 0xff]]) (.ref .shared pointee)
        (.slicePtr rvBufPtr 1) (.ref .shared .str)
    transmute (.slice rvU8Ty) = .error .unsupported ∧
      transmute .str = .ok (.slicePtr rvBufPtr 1) :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_transmute_bad_str_value`: a value that is no pointer with a
length shows no UTF-8. -/
theorem refute_step_v2_transmute_bad_str_value :
    transmuteMakesBadStrV2 (rvMem [rvBuf [rvB 65]]) (.ref .shared rvU8Ty)
        (.ptr rvBufPtr) (.ref .shared .str) = true ∧
      transmuteMakesBadStrV2 (rvMem [rvBuf [rvB 65]])
        (.ref .shared (.slice rvU8Ty)) (.slicePtr rvBufPtr 1)
        (.ref .shared .str) = false :=
  ⟨rfl, rfl⟩

/-- `transmuteMakesBadStrV2` looks only at a target that is a reference to a
`str`. It must look at more once a `transmute` can make one of these out of
bytes, here of "A". -/
theorem refute_step_v2_transmute_makes_str_in_value :
    let word (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩
    let wrapper (ty : MirTy) : MirTy := .struct_
      { id := 1, size := 16, alignLog2 := 3, fieldOffsets := [0] } [ty]
    let bytes : Val := .slicePtr rvBufPtr 1
    let makes (ty : MirTy → MirTy) (v : Val) :=
      evalTransmuteV2 (rvMem [rvBuf [rvB 65]])
        (ty (.ref .shared (.slice rvU8Ty))) v (ty (.ref .shared .str))
    evalTransmuteV2 (rvMem [rvBuf [rvB 65]]) (.array (.int .isize false) 2)
        (.array [word 1, word 1]) (.ref .shared .str) = .error .unsupported ∧
      makes (.ref .shared ·) (.ptr rvBufPtr) = .error .unsupported ∧
      makes (.array · 1) (.array [bytes]) = .error .unsupported ∧
      makes .option (.optionVal (some bytes)) = .error .unsupported ∧
      makes (.tuple [·]) (.tuple [bytes]) = .error .unsupported ∧
      makes wrapper (.tuple [bytes]) = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `step_v2_transmute_shared_ref_valid_in_mem`: `evalTransmuteV2`
re-validates the target shared reference with `refValidInMem`, faulting
`.undefined` when `&u8` pointing at `2` is transmuted to `&bool`. -/
theorem refute_step_v2_transmute_shared_ref_valid_in_mem :
    let mem : MemoryState := rvMem [rvBuf [rvB 2]]
    evalTransmuteV2 mem (.ref .shared rvU8Ty) (.ptr rvBufPtr)
        (.ref .shared .bool) = .error .undefined :=
  rfl

/-- Guard `step_v2_ptr_metadata_raw_str_dst_ty`: `evalRvalueV2`
`.unaryOp .ptrMetadata` on a raw `*const str` requires a `usize` destination
type. The read validates nothing about the target: the pointer below claims 9
bytes of a 2-byte allocation that is not UTF-8, and its metadata is still
9. -/
theorem refute_step_v2_ptr_metadata_raw_str_dst_ty :
    let localsTys : List MirTy := [.int .isize false, .rawPtr .shared .str]
    let rawStr : Val := .slicePtr ⟨some 2, 0, .isize⟩ 9
    let locals : List LocalSlot := [.immediate none, .immediate (some rawStr)]
    let mem : MemoryState := {
      nextAllocId := 3
      allocations := [{
        allocId := 2
        bytes := [.init 255 none, .init 254 none]
        alignLog2 := 0
        mutability := .shared
        live := true
      }]
    }
    evalRvalueV2 localsTys locals mem (.int .isize false)
      (.unaryOp .ptrMetadata (.copy { localId := 1, projection := [] })) =
      .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 9⟩, locals, mem) ∧
    evalRvalueV2 localsTys locals mem .bool
      (.unaryOp .ptrMetadata (.copy { localId := 1, projection := [] })) =
      .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_ptr_cast_slice_to_str_unsized_elem`: `evalPtrToPtrCastV2`
rejects a raw slice pointer with an unsized element type cast to a raw `str`
pointer. -/
theorem refute_step_v2_ptr_cast_slice_to_str_unsized_elem :
    (match evalPtrToPtrCastV2 (.rawPtr .shared (.slice .str))
        (.slicePtr ⟨some 1, 0, .isize⟩ 2) (.rawPtr .shared .str) with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_ptr_cast_str_to_slice_unsized_elem`: `evalPtrToPtrCastV2`
rejects a raw `str` pointer cast to a raw slice pointer with an unsized
element type. -/
theorem refute_step_v2_ptr_cast_str_to_slice_unsized_elem :
    (match evalPtrToPtrCastV2 (.rawPtr .shared .str)
        (.slicePtr ⟨some 1, 0, .isize⟩ 2) (.rawPtr .shared (.slice .str)) with
     | .error .unsupported => True
     | _ => False) :=
  trivial

private def tbDanglingRefAlloc : Allocation :=
  { allocId := 1
    alignLog2 := 0
    mutability := .mut
    bytes := [AllocByte.init 0 none]
    live := false }

private noncomputable def tbDanglingRefState : StateTb :=
  { frames := []
    nextFrameId := 1
    nextTag := 1
    tbState := { frames := [], allocTrees := [] }
    memTags := []
    allocRootTags := []
    callerMem := ⟨[]⟩
    mem := { nextAllocId := 2, allocations := [tbDanglingRefAlloc] } }

/-- Guard `tb_address_of_ref_valid`: `evalAddressOfRvalueTb` rejects
`&raw const (*r)` on a dangling reference as `.error .undefined`. -/
theorem refute_tb_address_of_ref_valid :
    evalAddressOfRvalueTb { localFacts := [] }
        [.ref .shared (.int .i8 false)]
        [.immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
        [.ptrTag (some 1)]
        tbDanglingRefState
        (.rawPtr .shared (.int .i8 false))
        .shared
        ⟨0, [.deref]⟩ =
      .error .undefined :=
  rfl

/-- Allocation 1 is a `u64` with root tag 1. -/
private noncomputable def tbOptionOfRefState : StateTb :=
  { frames := []
    nextFrameId := 1
    nextTag := 2
    tbState := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 8
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := ⟨[]⟩
    mem := {
      nextAllocId := 2
      allocations := [
        { allocId := 1, alignLog2 := 3, mutability := .mut, live := true
          bytes := List.replicate 8 (.init 7 none) }] } }

/-- Guards `ref_holders_tb_option`, `ref_holders_tb_option_raw`, and
`ref_holders_tb_option_payload`: only the sequential model has a layout for an
`Option<&u64>` that is not a payload enum. So in Tree Borrows, there is no
address of one in a local, by `&x` or `&raw const x`, whatever the facts say
about the result, and none of its payload. A move of a field, which first puts
such a local in memory like any other one, fails, too: the type has none. -/
theorem refute_tb_option_of_ref_address :
    let word : MirTy := .ref .shared (.int .i64 false)
    let slot : LocalSlot :=
      .immediate (some (.optionVal (some (.ptr ⟨some 1, 0, .isize⟩))))
    let borrow (facts : MiriTypeFacts) (ty : MirTy)
        (projs : List ProjectionElem) : Option FaultKind :=
      match evalRefRvalueTb { localFacts := [(1, facts)] } 1 [.option word]
          [slot] [.some (.ptrTag (some 1))] tbOptionOfRefState
          (.ref .shared ty) .shared ⟨0, projs⟩ with
      | .error k => some k
      | .ok _ => none
    borrow {} (.option word) [] = some .unsupported ∧
    borrow { isDynTrait := true } (.option word) [] = some .unsupported ∧
    borrow {} word [.downcast 1, .field 0 word] = some .unsupported ∧
    evalAddressOfRvalueTb { localFacts := [] } [.option word] [slot]
        [.some (.ptrTag (some 1))] tbOptionOfRefState
        (.rawPtr .shared (.option word)) .shared ⟨0, []⟩ =
      .error .unsupported ∧
    readPlaceTb [.option word] [slot] [.some (.ptrTag (some 1))]
        tbOptionOfRefState true ⟨0, [.field 0 word]⟩ = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

noncomputable def vtRvaluesDesc (tid : Nat) (reqMut : Bool) : VTableDesc := {
  traitId := tid
  concreteTy := .int .i32 false
  size := 4
  alignLog2 := 2
  methods := [{ slotIdx := 0, callee := 0, requiresMut := reqMut }]
}

/-- Guard `step_v2_unsize_dyn_to_dyn_src_mut`: `.cast .unsize` from
`&mut dyn Trait` to `&dyn Trait` rejects an invalid `&mut dyn Trait` pointing
at an immutable `.shared` allocation. -/
theorem refute_step_v2_unsize_dyn_to_dyn_src_mut :
    let roAlloc : Allocation := {
      allocId := 1
      alignLog2 := 2
      mutability := .shared
      bytes := [.init 1, .init 0, .init 0, .init 0]
      live := true
    }
    let roMem : MemoryState := { allocations := [roAlloc], nextAllocId := 2 }
    evalRvalueV2
      [.ref .shared (.dynTrait 0), .ref .mut (.dynTrait 0)]
      [.immediate none, .immediate (some (.dynPtr ⟨some 1, 0, .isize⟩ 0))]
      roMem
      (.ref .shared (.dynTrait 0))
      (.cast .unsize (.copy ⟨1, []⟩) (.ref .shared (.dynTrait 0)))
      [vtRvaluesDesc 0 false] = .error .undefined :=
  rfl

/-- Guard `step_v2_unsize_raw_dyn_to_dyn_vtable`: `.cast .unsize` from
`*mut dyn Trait` to `*const dyn Trait` rejects an out-of-bounds or
trait-mismatched vtable id as `.undefined`. -/
theorem refute_step_v2_unsize_raw_dyn_to_dyn_vtable :
    evalRvalueV2
      [.rawPtr .shared (.dynTrait 0), .rawPtr .mut (.dynTrait 0)]
      [.immediate none, .immediate (some (.dynPtr ⟨none, 4, .isize⟩ 1))]
      MemoryState.empty
      (.rawPtr .shared (.dynTrait 0))
      (.cast .unsize (.copy ⟨1, []⟩) (.rawPtr .shared (.dynTrait 0)))
      [vtRvaluesDesc 0 false] = .error .undefined ∧
    evalRvalueV2
      [.rawPtr .shared (.dynTrait 0), .rawPtr .mut (.dynTrait 0)]
      [.immediate none, .immediate (some (.dynPtr ⟨none, 4, .isize⟩ 0))]
      MemoryState.empty
      (.rawPtr .shared (.dynTrait 0))
      (.cast .unsize (.copy ⟨1, []⟩) (.rawPtr .shared (.dynTrait 0)))
      [vtRvaluesDesc 1 false] = .error .undefined :=
  ⟨rfl, rfl⟩

/-- Allocation `aid` with two bytes, which has been exposed if `exposed`. -/
private noncomputable def rvAddrMem (aid : AllocId) (live exposed : Bool) :
    MemoryState where
  nextAllocId := aid + 1
  allocations := [{
    allocId := aid
    alignLog2 := 0
    mutability := .mut
    bytes := [.init 7 none, .init 9 none]
    live := live
  }]
  exposedAllocs := if exposed then [(aid, .mut)] else []

/-- Guards `step_v2_ptr_to_int_live`, `step_v2_ptr_to_int_representable`,
`step_v2_ptr_to_int_in_bounds` and `step_v2_ptr_to_int_without_provenance`: only
a pointer into a live allocation with an address in the model, or to its end,
becomes an integer, and so does a small number without provenance. Nothing else
could get the same pointer back. -/
theorem refute_step_v2_ptr_to_int :
    let cast (mem : MemoryState) (aid : Option AllocId) (off : UInt64) :=
      match evalPtrToIntCastV2 mem (.rawPtr .shared rvU8Ty)
          (.ptr ⟨aid, off, .isize⟩) (.int .isize false) with
      | .ok _ => 0
      | .error .unsupported => 1
      | .error .undefined => 2
    let mem := rvAddrMem 2 true false
    cast mem (some 2) 2 = 0 ∧ cast (rvAddrMem 2 false false) (some 2) 0 = 1 ∧
      cast (rvAddrMem 4294967296 true false) (some 4294967296) 0 = 1 ∧
      cast mem (some 2) 3 = 1 ∧ cast mem none 4294967295 = 0 ∧
      cast mem none 4294967296 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `step_v2_int_to_ptr_dead` and `step_v2_int_to_ptr_dead_cast`: the
address of an allocation that is dead by now gives no pointer, which would show
the number that the model made up. -/
theorem refute_step_v2_int_to_ptr_dead :
    let refused (signed : Bool) :=
      let addr : ScalarVal :=
        ⟨.isize, signed, BitVec.ofNat 128 (allocBaseAddr 2)⟩
      match evalRvalueV2 [.rawPtr .shared rvU8Ty, .int .isize signed]
          [.immediate none, .immediate (some (.scalar addr))]
          (rvAddrMem 2 false true) (.rawPtr .shared rvU8Ty)
          (.cast .intToPtr (.copy ⟨1, []⟩) (.rawPtr .shared rvU8Ty)) with
      | .error .unsupported => true
      | _ => false
    refused false = true ∧ refused true = true :=
  ⟨rfl, rfl⟩

/-- Guard `tb_int_to_ptr_dead`: the same holds under Tree Borrows. -/
theorem refute_tb_int_to_ptr_dead :
    let st : StateTb := {
      frames := []
      nextFrameId := 1
      nextTag := 8
      tbState := { frames := [], allocTrees := [] }
      memTags := []
      allocRootTags := [(2, 7)]
      callerMem := ⟨[]⟩
      mem := rvAddrMem 2 false true
      exposedTags := [(2, 7)]
    }
    let addr : ScalarVal := ⟨.isize, false, BitVec.ofNat 128 (allocBaseAddr 2)⟩
    (match evalRvalueTb { localFacts := [] } Option.none
        [.rawPtr .shared rvU8Ty, .int .isize false]
        [.immediate none, .immediate (some (.scalar addr))]
        [.none, .none] st (.rawPtr .shared rvU8Ty)
        (.cast .intToPtr (.copy ⟨1, []⟩) (.rawPtr .shared rvU8Ty)) with
      | .error .unsupported => true
      | _ => false) = true :=
  rfl

/-- Guard `step_v2_int_to_ptr_no_const_to_mut_upgrade`: `.cast .intToPtr` in
Profile v2 fails closed with `.error .unsupported` when reconstituting a `*mut`
pointer from an allocation exposed only as `*const`. -/
theorem refute_step_v2_int_to_ptr_no_const_to_mut_upgrade :
    let liveAlloc : Allocation := {
      allocId := 2
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 7 none]
      live := true
    }
    let mem : MemoryState := {
      nextAllocId := 3
      allocations := [liveAlloc]
      exposedAllocs := [(2, .shared)]
    }
    let addrSv : ScalarVal := ⟨.isize, false, BitVec.ofNat 128 (allocBaseAddr 2)⟩
    (match evalRvalueV2 [.rawPtr .mut (.int .i8 false), .int .isize false]
        [.immediate none, .immediate (some (.scalar addrSv))] mem
        (.rawPtr .mut (.int .i8 false))
        (.cast .intToPtr (.copy ⟨1, []⟩) (.rawPtr .mut (.int .i8 false))) with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `tb_ptr_expose_restores_tag`: `evalRvalueTb` `.cast .intToPtr`
restores the exposed Tree Borrows tag recorded in `StateTb.exposedTags`. -/
theorem refute_tb_ptr_expose_restores_tag :
    let liveAlloc : Allocation := {
      allocId := 2
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 7 none]
      live := true
    }
    let st : StateTb := {
      frames := []
      nextFrameId := 1
      nextTag := 8
      tbState := { frames := [], allocTrees := [] }
      memTags := []
      allocRootTags := [(2, 7)]
      callerMem := ⟨[]⟩
      mem := {
        nextAllocId := 3
        allocations := [liveAlloc]
        exposedAllocs := [(2, .shared)]
      }
      exposedTags := [(2, 7)]
    }
    let addrSv : ScalarVal := ⟨.isize, false, BitVec.ofNat 128 (allocBaseAddr 2)⟩
    (match evalRvalueTb { localFacts := [] } Option.none
        [.rawPtr .shared (.int .i8 false), .int .isize false]
        [.immediate none, .immediate (some (.scalar addrSv))]
        [.none, .none] st (.rawPtr .shared (.int .i8 false))
        (.cast .intToPtr (.copy ⟨1, []⟩) (.rawPtr .shared (.int .i8 false))) with
     | .ok (.ptr ⟨Option.some 2, _, _⟩, .ptrTag (Option.some 7), _, _, _) => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_ref_packed_underaligned`: `evalRefRvalueV2` refuses
borrowing an under-aligned field of a `#[repr(packed)]` struct (both at a
misaligned offset and at offset 0 inside a 4-byte aligned allocation). -/
theorem refute_step_v2_ref_packed_underaligned :
    let packedTy : MirTy :=
      .struct_ ⟨91, 5, 0, [0, 1]⟩ [rvU8Ty, rvU32Ty]
    let unalignU32Ty : MirTy :=
      .struct_ ⟨92, 4, 0, [0]⟩ [rvU32Ty]
    let pVal : Val :=
      .tuple [.scalar ⟨.i8, false, BitVec.ofNat 128 7⟩,
        .scalar ⟨.i32, false, BitVec.ofNat 128 42⟩]
    evalRefRvalueV2 [.ref .shared rvU32Ty, packedTy]
      [.immediate none, .immediate (some pVal)] emptyMemory
      (.ref .shared rvU32Ty) .shared
      { localId := 1, projection := [.field 1 rvU32Ty] } =
      .error .unsupported ∧
    evalRefRvalueV2 [.ref .shared rvU32Ty, unalignU32Ty]
      [.immediate none, .indirect ⟨1, 0⟩] (v2MemOf v2MutInit4Alloc)
      (.ref .shared rvU32Ty) .shared
      { localId := 1, projection := [.field 0 rvU32Ty] } =
      .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_coerce_shared_struct_pointee_eq`:
`isCoerceSharedStructPairV2` refuses pointee-mismatched `&mut u8 -> &u32`
struct coercions and refuses `&u8 -> &mut u8` mutability upgrades. -/
theorem refute_step_v2_coerce_shared_struct_pointee_eq :
    let mutU8Wrap : MirTy := .struct_ ⟨101, 8, 3, [0]⟩ [.ref .mut rvU8Ty]
    let shrU8Wrap : MirTy := .struct_ ⟨102, 8, 3, [0]⟩ [.ref .shared rvU8Ty]
    let shrU32Wrap : MirTy := .struct_ ⟨103, 8, 3, [0]⟩ [.ref .shared rvU32Ty]
    isCoerceSharedStructPairV2 mutU8Wrap shrU32Wrap = false ∧
    isCoerceSharedStructPairV2 shrU8Wrap mutU8Wrap = false :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_coerce_shared_src_ref_valid`: `evalTransmuteV2` validates
the source `&mut T` wrapper struct against memory before coercing to `&T`,
faulting `.undefined` when the source points at a read-only allocation even
though the target `&T` would otherwise be valid. -/
theorem refute_step_v2_coerce_shared_src_ref_valid :
    let mutU8Wrap : MirTy := .struct_ ⟨101, 8, 3, [0]⟩ [.ref .mut rvU8Ty]
    let shrU8Wrap : MirTy := .struct_ ⟨102, 8, 3, [0]⟩ [.ref .shared rvU8Ty]
    let roAlloc : Allocation := { rvBuf [rvB 7] with mutability := .shared }
    evalTransmuteV2 (rvMem [roAlloc]) mutU8Wrap (.tuple [.ptr rvBufPtr])
        shrU8Wrap = .error .undefined :=
  rfl

/-- Guard `step_v2_float_neg_dst_ty`: `evalFloatUnOpRvalueV2` rejects negating
an `f32` operand into a `u32` destination with `.unsupported`. -/
theorem refute_step_v2_float_neg_dst_ty :
    (match evalRvalueV2
        [.int .i32 false, .float .f32]
        [.immediate none,
          .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 0⟩))]
        { allocations := [], nextAllocId := 1 }
        (.int .i32 false)
        (.unaryOp .neg (.copy { localId := 1, projection := [] })) with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_float_cmp_width_mismatch`: `evalFloatBinOpRvalueV2` rejects
comparing an `f32` operand against an `f64` operand with `.unsupported` before
reading the RHS value. -/
theorem refute_step_v2_float_cmp_width_mismatch :
    (match evalRvalueV2
        [.bool, .float .f32, .float .f64]
        [.immediate none,
          .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 0⟩)),
          .immediate none]
        { allocations := [], nextAllocId := 1 }
        .bool
        (.binaryOp .eq (.copy { localId := 1, projection := [] })
          (.copy { localId := 2, projection := [] })) with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_float_cmp_dst_bool`: `evalFloatBinOpRvalueV2` rejects a
float comparison whose destination type is not `.bool`. -/
theorem refute_step_v2_float_cmp_dst_bool :
    (match evalRvalueV2
        [.int .i8 false, .float .f32]
        [.immediate none,
          .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 0⟩))]
        { allocations := [], nextAllocId := 1 }
        (.int .i8 false)
        (.binaryOp .eq (.copy { localId := 1, projection := [] })
          (.copy { localId := 1, projection := [] })) with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `tb_float_neg_dst_ty`: `evalFloatUnOpRvalueTb` rejects negating an
`f32` operand into a `u32` destination with `.unsupported`, while valid `f32`
negation and `f32` `-0.0 == +0.0` comparison succeed under Tree Borrows. -/
theorem refute_tb_float_neg_dst_ty :
    (match evalRvalueTb { localFacts := [] } none
        [.int .i32 false, .float .f32]
        [.immediate none,
          .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 0⟩))]
        [.none, .none]
        tbDanglingRefState
        (.int .i32 false)
        (.unaryOp .neg (.copy { localId := 1, projection := [] })) with
     | .error .unsupported => True
     | _ => False) ∧
    (match evalRvalueTb { localFacts := [] } none
        [.float .f32, .float .f32]
        [.immediate none,
          .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 0⟩))]
        [.none, .none]
        tbDanglingRefState
        (.float .f32)
        (.unaryOp .neg (.copy { localId := 1, projection := [] })) with
     | .ok (.scalar sv, _, _, _, _) =>
       IntWidth.beq sv.width .i32 = true ∧ sv.signed = false ∧
         sv.bits = BitVec.ofNat 128 2147483648
     | _ => False) ∧
    (match evalRvalueTb { localFacts := [] } none
        [.bool, .float .f32, .float .f32]
        [.immediate none,
          .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 0⟩)),
          .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 2147483648⟩))]
        [.none, .none, .none]
        tbDanglingRefState
        .bool
        (.binaryOp .eq (.copy { localId := 1, projection := [] })
          (.copy { localId := 2, projection := [] })) with
     | .ok (.bool true, _, _, _, _) => True
     | _ => False) :=
  ⟨trivial, ⟨rfl, rfl, rfl⟩, trivial⟩
/-- Guard `step_v2_bits_transmute_fnptr_width`: `CastKind::Transmute` from
`MirTy.fnPtr` to an integer admits only 64-bit integers (`i64`/`u64`/`isize`/
`usize`) and preserves the bits of a function pointer without provenance
exactly. -/
theorem refute_step_v2_bits_transmute_fnptr_width :
    isBitsTransmutePairV2 (.fnPtr 7) (.int .i32 false) = false ∧
    isBitsTransmutePairV2 (.fnPtr 7) (.int .isize false) = true ∧
    evalBitsTransmuteV2 (.fnPtr 7)
        (.scalar ⟨.isize, false, BitVec.ofNat 128 0x1000⟩)
        (.int .isize false) =
      .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 0x1000⟩) :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `step_v2_transmute_makes_fn_ptr` and
`step_v2_shared_ref_shows_fn_ptr`: a `transmute` may not make a function pointer
out of an integer, not even inside another type or behind a shared reference.
Nor may it give a function pointer another signature. -/
theorem refute_step_v2_transmute_makes_fn_ptr :
    let word : MirTy := .int .isize false
    let bits : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 0x1000⟩
    let words := Val.array [bits, bits]
    let shared (ty : MirTy) : MirTy := .ref .shared ty
    evalBitsTransmuteV2 word bits (.fnPtr 7) = .error .unsupported ∧
    evalBitsTransmuteV2 (.nonZero .isize false) bits (.fnPtr 7) =
      .error .unsupported ∧
    evalBitsTransmuteV2 (.array word 2) words (.array (.fnPtr 7) 2) =
      .error .unsupported ∧
    evalBitsTransmuteV2 (.fnPtr 7) bits (.fnPtr 8) = .error .unsupported ∧
    evalBitsTransmuteV2 (.fnPtr 7) bits (.fnPtr 7) = .ok bits ∧
    evalBitsTransmuteV2 (.array (.fnPtr 7) 2) words (.array (.fnPtr 7) 2) =
      .ok words ∧
    isSharedRefTransmutePairV2 (shared word) (shared (.fnPtr 7)) = false ∧
    isSharedRefTransmutePairV2 (shared (.slice word))
      (shared (.slice (.fnPtr 7))) = false ∧
    isSharedRefTransmutePairV2 (shared (.slice (.fnPtr 7)))
      (shared (.slice (.fnPtr 7))) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Test union `union U32OrU64 { small: u32, wide: u64 }` (size 8, align 8). -/
noncomputable def rvUnionU32U64Ty : MirTy :=
  .union_ ⟨901, 8, 3, [0, 0]⟩ [.int .i32 false, .int .i64 false]

/-- Guard `step_v2_aggregate_union_uninit_tail`: building an 8-byte union from
its 4-byte `u32` field leaves bytes `4..8` `.uninit`, so reading the 8-byte
`u64` field faults `.undefined`, while reading the 4-byte `u32` field succeeds,
and a destination type mismatch fails closed `.unsupported`. -/
theorem refute_step_v2_aggregate_union_uninit_tail :
    let tys : List MirTy := [rvUnionU32U64Ty, .int .i32 false]
    let locals : List LocalSlot :=
      [.immediate none, .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 0x04030201⟩))]
    let uVal : Val := .bytes [
      .init 1 none, .init 2 none, .init 3 none, .init 4 none,
      .uninit, .uninit, .uninit, .uninit]
    evalRvalueV2 tys locals MemoryState.empty rvUnionU32U64Ty
      (.aggregateUnion rvUnionU32U64Ty 0 (.copy { localId := 1, projection := [] })) =
      .ok (uVal, locals, MemoryState.empty) ∧
    projectOneElemV2 rvUnionU32U64Ty uVal (.field 1 (.int .i64 false)) =
      .error .undefined ∧
    projectOneElemV2 rvUnionU32U64Ty uVal (.field 0 (.int .i32 false)) =
      .ok (.int .i32 false, .scalar ⟨.i32, false, BitVec.ofNat 128 0x04030201⟩) ∧
    evalRvalueV2 tys locals MemoryState.empty (.int .i64 false)
      (.aggregateUnion rvUnionU32U64Ty 0 (.copy { localId := 1, projection := [] })) =
      .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `step_v2_aggregate_raw_ptr_no_const_to_mut`: `Rvalue.aggregateRawPtr`
refuses fabricating `*mut [u8]` from a `*const ()` data pointer, while building
`*const [u8]` from `*const ()` + `usize` produces `.slicePtr p len`. -/
theorem refute_step_v2_aggregate_raw_ptr_no_const_to_mut :
    let sliceU8 : MirTy := .slice (.int .i8 false)
    let p : PtrVal := ⟨some 7, 16, .isize⟩
    let tys : List MirTy :=
      [.rawPtr .mut sliceU8, .rawPtr .shared .unit, .int .isize false]
    let locals : List LocalSlot :=
      [.immediate none, .immediate (some (.ptr p)),
       .immediate (some (.scalar ⟨.isize, false, BitVec.ofNat 128 12⟩))]
    evalRvalueV2 tys locals MemoryState.empty (.rawPtr .mut sliceU8)
      (.aggregateRawPtr sliceU8 .mut
        (.copy { localId := 1, projection := [] })
        (.copy { localId := 2, projection := [] })) =
      .error .unsupported ∧
    evalRvalueV2 tys locals MemoryState.empty (.rawPtr .shared sliceU8)
      (.aggregateRawPtr sliceU8 .shared
        (.copy { localId := 1, projection := [] })
        (.copy { localId := 2, projection := [] })) =
      .ok (.slicePtr p 12, locals, MemoryState.empty) :=
  ⟨rfl, rfl⟩

/-- Guards `step_v2_reify_fn_ptr_dst_ty`, `step_v2_unsafe_fn_ptr_check_val`, and
`step_v2_transmute_rejects_zero_prov`: `Rvalue.reifyFnPtr` refuses destination
type mismatches and overflowing callee indices while producing
`Val.ptr ⟨some 0, callee + 1, .isize⟩`, `CastKind.unsafeFnPointer` faults
`.undefined` on null function pointers, and `evalBitsTransmuteV2` fails closed
`.unsupported` when transmuting reserved symbolic provenance (`some 0`) into an
integer. -/
theorem refute_step_v2_reify_and_unsafe_fn_ptr :
    let tys : List MirTy := [.fnPtr 1, .fnDef 10, .fnPtr 2]
    let locals : List LocalSlot :=
      [.immediate none, .immediate (some .unit),
       .immediate (some (.scalar ⟨.isize, false, BitVec.ofNat 128 0⟩))]
    evalRvalueV2 tys locals MemoryState.empty (.fnPtr 2)
      (.reifyFnPtr 0 (.copy { localId := 1, projection := [] }) (.fnPtr 1)) =
      .error .unsupported ∧
    evalRvalueV2 tys locals MemoryState.empty (.fnPtr 1)
      (.reifyFnPtr 0 (.copy { localId := 1, projection := [] }) (.fnPtr 1)) =
      .ok (.ptr ⟨some 0, UInt64.ofNat 1, .isize⟩, locals, MemoryState.empty) ∧
    evalRvalueV2 tys locals MemoryState.empty (.fnPtr 1)
      (.cast .unsafeFnPointer (.copy { localId := 2, projection := [] }) (.fnPtr 1)) =
      .error .undefined ∧
    evalBitsTransmuteV2 (.fnPtr 1) (.ptr ⟨some 0, UInt64.ofNat 1, .isize⟩)
      (.int .isize false) = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- `Option<&mut i64>` as a null-niche payload enum (`start = 0`), or with a
niche at `start` otherwise. -/
noncomputable def nfRefOptTy (start : Nat) : MirTy :=
  .adtEnum
    { id := 9920, size := 8, alignLog2 := 3, discrWidth := .isize,
      discrSigned := true, discriminants := [0, 1], tagOffset := 0,
      tagWidth := .isize, tagSigned := false, tagValidStart := 0,
      tagValidEnd := 18446744073709551615, encoding := .niche 1 0 0 start }
    [.struct_ { id := 9921, size := 8, alignLog2 := 3, fieldOffsets := [] } [],
     .struct_ { id := 9922, size := 8, alignLog2 := 3, fieldOffsets := [0] }
       [.ref .mut (.int .i64 false)]]

/-- Guard `step_v2_ref_mut_niche_null_ref_only`: the reference payload of
`Option<&mut T>` may be borrowed mutably because a valid reference is never
the null niche; a niche at any other value is refused. -/
theorem refute_step_v2_ref_mut_niche_null_ref_only :
    adtNicheFieldUntaggedV2 (nfRefOptTy 0) 1 0 (.ref .mut (.int .i64 false)) = true ∧
    adtNicheFieldUntaggedV2 (nfRefOptTy 1) 1 0 (.ref .mut (.int .i64 false)) = false :=
  ⟨rfl, rfl⟩

/-- `enum Slot<T> { Empty, Full(T) }` of `size` bytes, where the null pointer at
offset 0 stands for `Empty`. -/
private noncomputable def nfSlotTy (size : Nat) (t : MirTy) : MirTy :=
  .adtEnum
    { id := 9930, size := size, alignLog2 := 3, discrWidth := .isize,
      discrSigned := true, discriminants := [0, 1], tagOffset := 0,
      tagWidth := .isize, tagSigned := false, tagValidStart := 0,
      tagValidEnd := 18446744073709551615, encoding := .niche 1 0 0 0 }
    [.struct_ ⟨9931, size, 3, []⟩ [], .struct_ ⟨9932, size, 3, [0]⟩ [t]]

/-- Guards `tb_mut_borrow_niche`, `tb_mut_borrow_niche_reference`,
`tb_mut_borrow_niche_thin`, `tb_mut_borrow_niche_behind_field`, and
`tb_mut_borrow_niche_nested`: only the sequential model borrows a `&[u8]`, or a
struct with a reference, mutably where its data pointer is the tag of an enum.
Tree Borrows refuses the borrow before it reads the local. -/
theorem refute_tb_mut_borrow_niche :
    let bytes : MirTy := .ref .shared (.slice (.int .i8 false))
    let word : MirTy := .ref .shared (.int .i64 false)
    let holder : MirTy := .struct_ ⟨9933, 8, 3, [0]⟩ [word]
    let slot := nfSlotTy 16 bytes
    let outer : MirTy := .struct_ ⟨9934, 16, 3, [0]⟩ [slot]
    let full (t : MirTy) : List ProjectionElem := [.downcast 1, .field 0 t]
    let st : StateTb := {
      frames := []
      nextFrameId := 1
      nextTag := 1
      tbState := { frames := [], allocTrees := [] }
      memTags := []
      allocRootTags := []
      callerMem := ⟨[]⟩
      mem := { nextAllocId := 1, allocations := [] }
    }
    (match evalRefRvalueTb {} 1 [slot, .ref .mut bytes]
        [.dead, .dead] [.none, .none] st (.ref .mut bytes) .mut
        ⟨0, full bytes⟩ with
      | .error .unsupported => true
      | _ => false) = true ∧
    projsDowncastMutUnsafeV2 slot (full bytes) = false ∧
    mutBorrowOnlySequentialV2 slot (full bytes) = true ∧
    mutBorrowOnlySequentialV2 (nfSlotTy 8 holder) (full holder) = true ∧
    mutBorrowOnlySequentialV2 (nfSlotTy 8 word) (full word) = false ∧
    mutBorrowOnlySequentialV2 outer (.field 0 slot :: full bytes) = true ∧
    mutBorrowOnlySequentialV2 (nfSlotTy 16 outer)
      (full outer ++ .field 0 slot :: full bytes) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Allocation 2, which is dead, has two bytes. -/
private noncomputable def esMem : MemoryState :=
  { allocations := [⟨2, 0, .mut, [.init 1 none, .init 1 none], false⟩]
    nextAllocId := 3 }

private noncomputable def esLocals : List LocalSlot :=
  [.immediate none, .immediate (some (.ptr ⟨some 2, 0, .isize⟩))]

private noncomputable def esFault {α : Type} : Except FaultKind α → Option FaultKind
  | .ok _ => none
  | .error k => some k

/-- Guards `empty_spans_borrow` and `empty_spans_borrow_tb`: a borrow of a place
of zero bytes in a dead allocation has no verdict, because Rust accepts it. -/
theorem refute_empty_span_borrow :
    let byte := MirTy.int .i8 false
    let tys (elem : MirTy) : List MirTy := [.unit, .ref .shared (.array elem 2)]
    let second : List ProjectionElem := [.deref, .constantIndex 1 2 false]
    let borrow (elem : MirTy) := placeAddrV2 (tys elem) esLocals esMem true 1 second
    let borrowTb (elem : MirTy) :=
      placeAddrTb (tys elem) esLocals [.none, .none]
        { frames := [], nextFrameId := 0, nextTag := 1, tbState := ⟨[], []⟩,
          memTags := [], allocRootTags := [], mem := esMem } 1 second
    esFault (borrow .unit) = some .unsupported ∧
    esFault (borrow byte) = some .undefined ∧
    esFault (borrowTb .unit) = some .unsupported ∧
    esFault (borrowTb byte) = some .undefined :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `empty_spans_borrow_unknown` and `empty_spans_borrow_tb_unknown`: the
same if no allocation has the identifier. Guards
`empty_spans_read_discriminant*`: so has a read of the discriminant of an enum
without bytes in such a place. -/
theorem refute_empty_span_unknown_borrow :
    let byte := MirTy.int .i8 false
    let only : MirTy :=
      .adtEnum ⟨91, 0, 0, .isize, true, [0], 0, .i8, false, 0, 0, .single⟩
        [.struct_ ⟨92, 0, 0, []⟩ []]
    let tys (pointee : MirTy) : List MirTy := [.unit, .ref .shared pointee]
    let locals (aid : AllocId) : List LocalSlot :=
      [.immediate none, .immediate (some (.ptr ⟨some aid, 0, .isize⟩))]
    let second : List ProjectionElem := [.deref, .constantIndex 1 2 false]
    let borrow (elem : MirTy) :=
      placeAddrV2 (tys (.array elem 2)) (locals 9) esMem true 1 second
    let borrowTb (elem : MirTy) :=
      placeAddrTb (tys (.array elem 2)) (locals 9) [.none, .none]
        { frames := [], nextFrameId := 0, nextTag := 1, tbState := ⟨[], []⟩,
          memTags := [], allocRootTags := [], mem := esMem } 1 second
    let discriminant (pointee : MirTy) (elem : ProjectionElem) (aid : AllocId) :=
      esFault (readProjMemDiscriminantV2 (tys pointee) (locals aid) esMem
        (.int .isize true) ⟨1, [.deref, elem]⟩)
    let array := discriminant (.array only 2) (.constantIndex 1 2 false)
    let sized := discriminant (.struct_ ⟨93, 1, 0, [0, 0]⟩ [only, byte]) (.field 0 only)
    esFault (borrow .unit) = some .unsupported ∧
    esFault (borrow byte) = some .undefined ∧
    esFault (borrowTb .unit) = some .unsupported ∧
    esFault (borrowTb byte) = some .undefined ∧
    [array 2, array 9] = [some .unsupported, some .unsupported] ∧
    [sized 2, sized 9] = [some .undefined, some .undefined] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end GuardMutation
