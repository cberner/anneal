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
import Trusted.MirSemantics.Step.PlacesV2
import StepPlacesSanity

/-!
# Leaf Guard Refutations for `Trusted.MirSemantics.Step.PlacesV2`

Direct-call negative refutations decoupled from `Boundary.lean` and
`GuardRefuteBase.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Guard `step_v2_partial_tuple_move_moved_field`: moving an already moved
tuple field faults with `.undefined`. -/
theorem refute_step_v2_partial_tuple_move_moved_field :
    (match readPlaceV2 [.unit, overflowPairU8] partialPairLocals
        MemoryState.empty true
        { localId := 1, projection := [.field 1 .bool] } with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_partial_tuple_copy_moved_field`: copying an already moved
tuple field faults with `.undefined`. -/
theorem refute_step_v2_partial_tuple_copy_moved_field :
    (match readPlaceV2 [.unit, overflowPairU8] partialPairLocals
        MemoryState.empty false
        { localId := 1, projection := [.field 1 .bool] } with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_partial_tuple_whole_read`: reading a partially moved tuple
as a whole faults with `.undefined`, for both copies and moves. -/
theorem refute_step_v2_partial_tuple_whole_read :
    (match readPlaceV2 [.unit, overflowPairU8] partialPairLocals
        MemoryState.empty false { localId := 1, projection := [] } with
     | .error .undefined => True
     | _ => False) ∧
    (match readPlaceV2 [.unit, overflowPairU8] partialPairLocals
        MemoryState.empty true { localId := 1, projection := [] } with
     | .error .undefined => True
     | _ => False) :=
  ⟨trivial, trivial⟩

/-- Guard `step_v2_constant_index_min_len`: `ConstantIndex` rejects arrays
shorter than `minLength` as `.undefined`. -/
theorem refute_step_v2_constant_index_min_len :
    constantIndexOffset 2 0 4 false = .error .undefined :=
  rfl

/-- Guard `step_v2_constant_index_oob`: `ConstantIndex` rejects out-of-bounds
indices `off ≥ len` as `.undefined`. -/
theorem refute_step_v2_constant_index_oob :
    constantIndexOffset 2 3 2 false = .error .undefined :=
  rfl

/-- Guard `step_v2_read_deref_proj_raw_misaligned`: reading a sub-field
`(*p).1` (`bool`) through a misaligned `*const (u32, bool)` faults with
`.undefined` even though the `bool` leaf itself has alignment 1. -/
theorem refute_step_v2_read_deref_proj_raw_misaligned :
    (match readPlaceV2
        [.bool, .rawPtr .shared (.tuple [.int .i32 false, .bool])]
        [.immediate none, .immediate (some (.ptr ⟨some 1, 1, .isize⟩))]
        { allocations := [{
            allocId := 1
            alignLog2 := 2
            mutability := .shared
            bytes := [
              .init 0 none, .init 0 none, .init 0 none, .init 0 none,
              .init 0 none, .init 1 none, .init 0 none, .init 0 none
            ]
            live := true
          }], nextAllocId := 2 }
        false
        { localId := 1, projection := [.deref, .field 1 .bool] } with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_read_deref_proj_no_prov_misaligned`: reading a zero-sized
element `(*p)[0]` (`[u32; 0]`, align 4) through a provenance-free misaligned
`*const [[u32; 0]; 2]` at address `2` faults with `.undefined`. -/
theorem refute_step_v2_read_deref_proj_no_prov_misaligned :
    (match readPlaceV2
        [.array (.int .i32 false) 0,
         .rawPtr .shared (.array (.array (.int .i32 false) 0) 2)]
        [.immediate none, .immediate (some (.ptr ⟨none, 2, .isize⟩))]
        MemoryState.empty
        false
        { localId := 1, projection := [.deref, .constantIndex 0 1 false] } with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_rodata_ref_mut`: evaluating `.rodataRef` at a mutable
`&mut T` reference type fails closed with `.unsupported`. -/
theorem refute_step_v2_rodata_ref_mut :
    (match evalRodataRefConstV2
        (.ref .mut (.int .i8 false)) [.init 5] 0 0 none
        [.immediate none] emptyMemory with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_rodata_slice_ref_mut`: evaluating `.rodataRef` at a mutable
`&mut [T]` slice reference type fails closed with `.unsupported`. -/
theorem refute_step_v2_rodata_slice_ref_mut :
    (match evalRodataRefConstV2
        (.ref .mut (.slice (.int .i8 false))) [.init 5] 0 0 (some 1)
        [.immediate none] emptyMemory with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_rodata_raw_ptr_mut`: evaluating `.rodataRef` at a mutable
`*mut T` raw-pointer type fails closed with `.unsupported`. -/
theorem refute_step_v2_rodata_raw_ptr_mut :
    (match evalRodataRefConstV2
        (.rawPtr .mut (.int .i8 false)) [.init 5] 0 0 none
        [.immediate none] emptyMemory with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_rodata_raw_slice_mut`: evaluating `.rodataRef` at a mutable
`*mut [T]` raw-slice type fails closed with `.unsupported`. -/
theorem refute_step_v2_rodata_raw_slice_mut :
    (match evalRodataRefConstV2
        (.rawPtr .mut (.slice (.int .i8 false))) [.init 5] 0 0 (some 1)
        [.immediate none] emptyMemory with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_read_indirect_proj_propagates_error`: reading an unsupported
field projection from an uninitialized `.indirect` local propagates
`.error .unsupported` from `projectMemoryLayoutV2` rather than falling back to
a whole-local load and turning it into `.error .undefined`. -/
theorem refute_step_v2_read_indirect_proj_propagates_error :
    (match readPlaceV2
        [.unit, .tuple [.int .i8 false, .bool]]
        [.immediate none, .indirect ⟨1, 0⟩]
        { allocations := [{
            allocId := 1
            alignLog2 := 0
            mutability := .mut
            bytes := [.uninit, .uninit]
            live := true
          }], nextAllocId := 2 }
        false
        { localId := 1, projection := [.field 5 .bool] } with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_index_dead_local`: `ProjectionElem.index` through a dead
`usize` index local faults with `.undefined`. -/
theorem refute_step_v2_index_dead_local :
    (match readPlaceV2
        [.int .i8 false, .array (.int .i8 false) 2, .int .isize false]
        [.immediate none,
         .immediate (some (.array [.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩,
           .scalar ⟨.i8, false, BitVec.ofNat 128 2⟩])),
         .dead]
        emptyMemory false ⟨1, [.index 2]⟩ with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_index_uninit_local`: `ProjectionElem.index` through an
uninitialized `usize` index local faults with `.undefined`. -/
theorem refute_step_v2_index_uninit_local :
    (match readPlaceV2
        [.int .i8 false, .array (.int .i8 false) 2, .int .isize false]
        [.immediate none,
         .immediate (some (.array [.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩,
           .scalar ⟨.i8, false, BitVec.ofNat 128 2⟩])),
         .immediate none]
        emptyMemory false ⟨1, [.index 2]⟩ with
     | .error .undefined => True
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

/-- Guard `step_v2_read_place_deref_nested_ref_valid`: dereferencing a `&&u32`
local whose stored inner `&u32` is dangling faults `.undefined`. -/
theorem refute_step_v2_read_place_deref_nested_ref_valid :
    (match readPlaceV2
        [.ref .shared (.ref .shared (.int .i32 false))]
        [.immediate (some (.ptr ⟨some 3, 0, .isize⟩))]
        nestedU32Mem false ⟨0, [.deref]⟩ with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_rec_proj_ty`: a static field projection of a recursive
struct checks the captured field type against the unfolded definition. -/
theorem refute_step_v2_rec_proj_ty :
    stepProjectedTyV2 sRecTy [.field 1 (.int .i8 false)] = none :=
  rfl

/-- Guard `step_v2_rec_mem_proj_ty`: a memory field projection of a recursive
struct checks the captured field type. -/
theorem refute_step_v2_rec_mem_proj_ty :
    projectMemoryLayoutV2 sRecTy [.field 1 (.int .i8 false)] =
      .error .unsupported :=
  rfl

/-- Guard `step_v2_rec_imm_proj_ty`: an immediate field projection of a
recursive struct checks the captured field type. -/
theorem refute_step_v2_rec_imm_proj_ty :
    projectOneElemV2 sRecTy
        (.tuple [.scalar ⟨.i64, false, 1⟩, .scalar ⟨.i64, false, 5⟩,
          .optionVal none])
        (.field 1 (.int .i8 false)) = .error .unsupported :=
  rfl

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
tag), 6 is `Some(true)` (`Option<bool>`, a niche), 7 is an empty
`Some(Vec<()>)`, and 8 is `Some(())`. -/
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
      (.optionVal (some (.vec ⟨none, 1, .isize⟩ 0 0))),
    dcAlloc 8 0 (.option .unit) (.optionVal (some .unit))]
  nextAllocId := 9
}

/-- Guard `step_v2_downcast_none_unsupported`: the `Some` payload of an
in-memory `None` is `.unsupported`, for both a niche and a direct tag. -/
theorem refute_step_v2_downcast_none_unsupported :
    projectMemoryPlaceV2 dcMem 3 0 (.option (.box dcU8)) []
        [.downcast 1, .field 0 (.box dcU8)] = .error .unsupported ∧
    projectMemoryPlaceV2 dcMem 5 0 (.option dcU32) []
        [.downcast 1, .field 0 dcU32] = .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_downcast_niche_offset`: the payload of a null-pointer
niche `Option<Box<u8>>` is at offset 0. -/
theorem refute_step_v2_downcast_niche_offset :
    projectMemoryPlaceV2 dcMem 1 0 (.option (.box dcU8)) []
        [.downcast 1, .field 0 (.box dcU8)] = .ok (.box dcU8, 0) :=
  rfl

/-- Guard `step_v2_downcast_tag_offset`: the payload of a direct-tag
`Option<u32>` follows its 4-byte tag. -/
theorem refute_step_v2_downcast_tag_offset :
    projectMemoryPlaceV2 dcMem 4 0 (.option dcU32) []
        [.downcast 1, .field 0 dcU32] = .ok (dcU32, 4) :=
  rfl

/-- Guard `step_v2_downcast_bool_unit`: only the sequential model has an offset
for the payload of an `Option<bool>` or `Option<()>`. -/
theorem refute_step_v2_downcast_bool_unit :
    optionSomeOffsetV2 .bool = none ∧ optionSomeOffsetV2 .unit = none :=
  ⟨rfl, rfl⟩

/-- Guards `step_v2_payload_offset_bool` and `step_v2_payload_offset_unit`:
`Option<bool>` keeps its payload in the niche at offset 0, and `Option<()>`
after a tag. -/
theorem refute_step_v2_payload_offset :
    projectMemoryPlaceV2 dcMem 6 0 (.option .bool) []
        [.downcast 1, .field 0 .bool] = .ok (.bool, 0) ∧
    projectMemoryPlaceV2 dcMem 8 0 (.option .unit) []
        [.downcast 1, .field 0 .unit] = .ok (.unit, 1) :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_downcast_vec_zst`: in-memory payload projection of
`Option<Vec<()>>` remains conservatively unsupported. -/
theorem refute_step_v2_downcast_vec_zst :
    projectMemoryPlaceV2 dcMem 7 0 (.option (.vec .unit)) []
        [.downcast 1, .field 0 (.vec .unit)] = .error .unsupported :=
  rfl

/-- Guard `step_v2_downcast_field_ty`: the downcast field type must be the
payload type. -/
theorem refute_step_v2_downcast_field_ty :
    projectMemoryPlaceV2 dcMem 4 0 (.option dcU32) []
        [.downcast 1, .field 0 dcU8] = .error .unsupported :=
  rfl

/-- A struct whose only field, at offset 0, is an `Option<u32>`, so that
`dcMem`'s allocations 4 and 5 also hold one. -/
noncomputable def dcOptStruct : MirTy :=
  .struct_ ⟨77, 8, 2, [0]⟩ [.option dcU32]

/-- Guards `step_v2_read_indirect_downcast` and
`step_v2_read_indirect_field_downcast`: a promoted (`.indirect`) local reads
an `Option` payload through `as Some`, directly or below a struct field, and
the payload of an in-memory `None` is `.unsupported`. -/
theorem refute_step_v2_read_indirect_downcast :
    readPlaceV2 [.unit, .option dcU32] [.immediate none, .indirect ⟨4, 0⟩]
        dcMem false
        { localId := 1, projection := [.downcast 1, .field 0 dcU32] } =
      .ok (dcU32, some (dcU32Val 7), [.immediate none, .indirect ⟨4, 0⟩],
        dcMem) ∧
    readPlaceV2 [.unit, .option dcU32] [.immediate none, .indirect ⟨5, 0⟩]
        dcMem false
        { localId := 1, projection := [.downcast 1, .field 0 dcU32] } =
      .error .unsupported ∧
    readPlaceV2 [.unit, dcOptStruct] [.immediate none, .indirect ⟨4, 0⟩]
        dcMem false { localId := 1, projection :=
          [.field 0 (.option dcU32), .downcast 1, .field 0 dcU32] } =
      .ok (dcU32, some (dcU32Val 7), [.immediate none, .indirect ⟨4, 0⟩],
        dcMem) :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `step_v2_downcast_read_place`: reading `((*r) as Some).0` reads the
payload of the `Option` that `r` points at. -/
theorem refute_step_v2_downcast_read_place :
    readDerefProjectedV2 [] dcMem true (.option dcU32)
        (.immediate (some (.ptr ⟨some 4, 0, .isize⟩)))
        [.downcast 1, .field 0 dcU32] =
      .ok (dcU32, some (dcU32Val 7), [], dcMem) :=
  rfl

/-- Guard `step_v2_move_variant_fields_only`: only fields and variants of a
local may be moved out of it, not the elements of an array. -/
theorem refute_step_v2_move_variant_fields_only :
    readPlaceV2 [.array dcU32 1] [.immediate (some (.array [dcU32Val 7]))]
        MemoryState.empty true ⟨0, [.constantIndex 0 1 false]⟩ =
      .error .unsupported :=
  rfl

/-- Guard `step_v2_ptr_offset_neg_underflow`: negative `evalPtrOffsetV2`
stepping before byte `0` of a live allocation (`offset = 1`, `count = -2`)
faults with `.undefined` instead of silently saturating `1 - 2 = 0`. -/
theorem refute_step_v2_ptr_offset_neg_underflow :
    evalPtrOffsetV2 (v2MemOf v2MutInit4Alloc) 1 ⟨some 1, 1, .isize⟩
      (v2IsizeBits (Nat.pow 2 64 - 2)) = .error .undefined :=
  rfl

/-- Guard `step_v2_ptr_offset_neg_start_oob`: negative `evalPtrOffsetV2`
starting past the end of a live 4-byte allocation (`offset = 6`, `count = -1`)
faults with `.undefined` even though `delta <= offset`. -/
theorem refute_step_v2_ptr_offset_neg_start_oob :
    evalPtrOffsetV2 (v2MemOf v2MutInit4Alloc) 1 ⟨some 1, 6, .isize⟩
      (v2IsizeBits (Nat.pow 2 64 - 1)) = .error .undefined :=
  rfl

/-- Guard `step_v2_ptr_offset_neg_null`: negative `evalPtrOffsetV2` on a
provenance-free pointer faults with `.undefined`. -/
theorem refute_step_v2_ptr_offset_neg_null :
    evalPtrOffsetV2 MemoryState.empty 1 ⟨none, 8, .isize⟩
      (v2IsizeBits (Nat.pow 2 64 - 1)) = .error .undefined :=
  rfl

/-- Guard `step_v2_ptr_offset_neg_dead_alloc`: negative `evalPtrOffsetV2` on a
deallocated (`live = false`) allocation faults with `.undefined`. -/
theorem refute_step_v2_ptr_offset_neg_dead_alloc :
    evalPtrOffsetV2 (v2MemOf v2DeadAlloc) 1 ⟨some 1, 2, .isize⟩
      (v2IsizeBits (Nat.pow 2 64 - 1)) = .error .undefined :=
  rfl

/-- Guard `step_v2_read_no_prov_non_zst`: dereferencing a provenance-free
(`IntToPtr`) `*const u8` at non-null aligned address `8` faults with
`.undefined` because `u8` is non-zero-sized. -/
theorem refute_step_v2_read_no_prov_non_zst :
    (match readPlaceV2
        [.unit, .rawPtr .shared u8Ty]
        [.immediate (some .unit), .immediate (some (.ptr ⟨none, 8, .isize⟩))]
        MemoryState.empty
        false
        ⟨1, [.deref]⟩ with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- `#[repr(C)] struct S1 { x: u64, z: () }` (`size = 8`, `z` at offset `8`). -/
private noncomputable def zstTrailingS1Ty : MirTy :=
  .struct_ ⟨201, 8, 3, [0, 8]⟩ [.int .i64 false, .unit]

/-- `#[repr(C)] struct S2 { x: u64, y: u64, z: () }` (`size = 16`, `z` at
offset `16`). -/
private noncomputable def zstTrailingS2Ty : MirTy :=
  .struct_ ⟨202, 16, 3, [0, 8, 16]⟩ [.int .i64 false, .int .i64 false, .unit]

/-- `#[repr(C)] struct S0 { z: (), x: u64 }` (`size = 8`, `z` at offset `0`). -/
private noncomputable def zstLeadingS0Ty : MirTy :=
  .struct_ ⟨203, 8, 3, [0, 0]⟩ [.unit, .int .i64 false]

/-- `enum SingleZst { A(()) }` (1-variant zero-sized payload enum). -/
private noncomputable def zstSingleEnumTy : MirTy :=
  .adtEnum ⟨204, 0, 0, .isize, true, [0], 0, .i8, false, 0, 0, .single⟩
    [.struct_ ⟨205, 0, 0, [0]⟩ [.unit]]

/-- `#[repr(C)] struct SE1 { x: u64, e: SingleZst }` (`e` at offset `8`). -/
private noncomputable def zstTrailingEnumSE1Ty : MirTy :=
  .struct_ ⟨206, 8, 3, [0, 8]⟩ [.int .i64 false, zstSingleEnumTy]

/-- `#[repr(C)] struct SE2 { x: u64, y: u64, e: SingleZst }` (`e` at offset
`16`). -/
private noncomputable def zstTrailingEnumSE2Ty : MirTy :=
  .struct_ ⟨207, 16, 3, [0, 8, 16]⟩
    [.int .i64 false, .int .i64 false, zstSingleEnumTy]

/-- `#[repr(C)] struct SE0 { e: SingleZst, x: u64 }` (`e` at offset `0`). -/
private noncomputable def zstLeadingEnumSE0Ty : MirTy :=
  .struct_ ⟨208, 8, 3, [0, 0]⟩ [zstSingleEnumTy, .int .i64 false]

/-- 8-byte aligned allocation `1` with liveness `live`. -/
private noncomputable def zstTestMem (live : Bool) : MemoryState :=
  { allocations := [{
      allocId := 1
      alignLog2 := 3
      mutability := .shared
      bytes := [
        .init 0 none, .init 0 none, .init 0 none, .init 0 none,
        .init 0 none, .init 0 none, .init 0 none, .init 0 none
      ]
      live := live
    }], nextAllocId := 2 }

/-- Guard `step_v2_read_deref_proj_no_prov_nonzero_zst`: reading a trailing
zero-sized field `(*p).z` (`subOff = 8`) through a provenance-free aligned
raw pointer (`8usize as *const S1`) faults with `.undefined`, while reading a
zero-offset zero-sized field `(*p).z` (`subOff = 0`) still succeeds. -/
theorem refute_step_v2_read_deref_proj_no_prov_nonzero_zst :
    let locals : List LocalSlot :=
      [.immediate none, .immediate (some (.ptr ⟨none, 8, .isize⟩))]
    readPlaceV2 [.unit, .rawPtr .shared zstTrailingS1Ty] locals
        MemoryState.empty false
        { localId := 1, projection := [.deref, .field 1 .unit] } =
      .error .undefined ∧
    readPlaceV2 [.unit, .rawPtr .shared zstLeadingS0Ty] locals
        MemoryState.empty false
        { localId := 1, projection := [.deref, .field 0 .unit] } =
      .ok (.unit, some .unit, locals, MemoryState.empty) :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_read_deref_proj_dangling_nonzero_zst`: reading a trailing
zero-sized field `(*p).z` (`subOff = 8`) through a dangling raw pointer after
`StorageDead` faults with `.undefined`, while the same read on a live
allocation and a zero-offset zero-sized read (`subOff = 0`) on the dangling
allocation both succeed. -/
theorem refute_step_v2_read_deref_proj_dangling_nonzero_zst :
    let locals : List LocalSlot :=
      [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
    let deadMem := zstTestMem false
    let liveMem := zstTestMem true
    readPlaceV2 [.unit, .rawPtr .shared zstTrailingS1Ty] locals
        deadMem false
        { localId := 1, projection := [.deref, .field 1 .unit] } =
      .error .undefined ∧
    readPlaceV2 [.unit, .rawPtr .shared zstTrailingS1Ty] locals
        liveMem false
        { localId := 1, projection := [.deref, .field 1 .unit] } =
      .ok (.unit, some .unit, locals, liveMem) ∧
    readPlaceV2 [.unit, .rawPtr .shared zstLeadingS0Ty] locals
        deadMem false
        { localId := 1, projection := [.deref, .field 0 .unit] } =
      .ok (.unit, some .unit, locals, deadMem) :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `step_v2_read_deref_proj_oob_nonzero_zst`: reading a trailing
zero-sized field `(*p).z` (`subOff = 16`) through an out-of-bounds raw pointer
pointing at an 8-byte live allocation (`(&raw const a_u64) as *const S2`)
faults with `.undefined`, while an in-bounds `subOff = 8` read succeeds. -/
theorem refute_step_v2_read_deref_proj_oob_nonzero_zst :
    let locals : List LocalSlot :=
      [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
    let liveMem := zstTestMem true
    readPlaceV2 [.unit, .rawPtr .shared zstTrailingS2Ty] locals
        liveMem false
        { localId := 1, projection := [.deref, .field 2 .unit] } =
      .error .undefined ∧
    readPlaceV2 [.unit, .rawPtr .shared zstTrailingS1Ty] locals
        liveMem false
        { localId := 1, projection := [.deref, .field 1 .unit] } =
      .ok (.unit, some .unit, locals, liveMem) :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_read_deref_proj_downcast_dangling_nonzero_zst`: downcasting
and reading a trailing zero-sized 1-variant enum field `((*p).e as A).0`
(`subOff = 8`) through a dangling raw pointer faults with `.undefined`, while
the same read on a live allocation and a zero-offset downcast (`subOff = 0`)
on the dangling allocation succeed. -/
theorem refute_step_v2_read_deref_proj_downcast_dangling_nonzero_zst :
    let locals : List LocalSlot :=
      [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
    let deadMem := zstTestMem false
    let liveMem := zstTestMem true
    readPlaceV2 [.unit, .rawPtr .shared zstTrailingEnumSE1Ty] locals
        deadMem false
        { localId := 1,
          projection := [.deref, .field 1 zstSingleEnumTy, .downcast 0, .field 0 .unit] } =
      .error .undefined ∧
    readPlaceV2 [.unit, .rawPtr .shared zstTrailingEnumSE1Ty] locals
        liveMem false
        { localId := 1,
          projection := [.deref, .field 1 zstSingleEnumTy, .downcast 0, .field 0 .unit] } =
      .ok (.unit, some .unit, locals, liveMem) ∧
    readPlaceV2 [.unit, .rawPtr .shared zstLeadingEnumSE0Ty] locals
        deadMem false
        { localId := 1,
          projection := [.deref, .field 0 zstSingleEnumTy, .downcast 0, .field 0 .unit] } =
      .ok (.unit, some .unit, locals, deadMem) :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `step_v2_read_deref_proj_downcast_oob_nonzero_zst`: downcasting and
reading a trailing zero-sized 1-variant enum field `((*p).e as A).0`
(`subOff = 16 > 8`) through an out-of-bounds raw pointer faults with
`.undefined`, while an in-bounds `subOff = 8` downcast read succeeds. -/
theorem refute_step_v2_read_deref_proj_downcast_oob_nonzero_zst :
    let locals : List LocalSlot :=
      [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
    let liveMem := zstTestMem true
    readPlaceV2 [.unit, .rawPtr .shared zstTrailingEnumSE2Ty] locals
        liveMem false
        { localId := 1,
          projection := [.deref, .field 2 zstSingleEnumTy, .downcast 0, .field 0 .unit] } =
      .error .undefined ∧
    readPlaceV2 [.unit, .rawPtr .shared zstTrailingEnumSE1Ty] locals
        liveMem false
        { localId := 1,
          projection := [.deref, .field 1 zstSingleEnumTy, .downcast 0, .field 0 .unit] } =
      .ok (.unit, some .unit, locals, liveMem) :=
  ⟨rfl, rfl⟩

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

/-- Guard `step_v2_adt_downcast_variant`: the field of a variant other than
the one an immediate value holds is `.undefined`. -/
theorem refute_step_v2_adt_downcast_variant :
    projectValFieldV2 seETy (.adtVal 1 (.tuple [seU16 4]))
        [.downcast 0, .field 0 (.int .i32 false)] = .error .undefined ∧
    projectValFieldV2 seETy (.adtVal 1 (.tuple [seU16 4]))
        [.downcast 1, .field 0 (.int .i16 false)] =
      .ok (.int .i16 false, seU16 4) :=
  ⟨rfl, rfl⟩

/-- Allocation 1 holds `E::B(4)`, aligned to 4. -/
noncomputable def seMem : MemoryState := {
  allocations := [dcAlloc 1 2 seETy (.adtVal 1 (.tuple [seU16 4]))]
  nextAllocId := 2
}

/-- Guard `step_v2_adt_mem_downcast_variant`: in memory too, the field of a
variant the enum does not hold is `.unsupported`; the field of the variant it
holds is at its offset in the enum. -/
theorem refute_step_v2_adt_mem_downcast_variant :
    projectMemoryPlaceV2 seMem 1 0 seETy []
        [.downcast 0, .field 0 (.int .i32 false)] = .error .unsupported ∧
    projectMemoryPlaceV2 seMem 1 0 seETy []
        [.downcast 1, .field 0 (.int .i16 false)] = .ok (.int .i16 false, 2) :=
  ⟨rfl, rfl⟩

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

/-- Guards `step_v2_adt_rec_downcast` and `step_v2_adt_rec_mem_downcast`: the
field of the variant a recursive payload enum holds is readable, immediately
and in memory (at offset 1). -/
theorem refute_step_v2_adt_rec_downcast :
    projectValFieldV2 srTy (.adtVal 0 (.tuple [srU8 7]))
        [.downcast 0, .field 0 (.int .i8 false)] = .ok (.int .i8 false, srU8 7) ∧
    projectMemoryPlaceV2 srMem 1 0 srTy []
        [.downcast 0, .field 0 (.int .i8 false)] = .ok (.int .i8 false, 1) :=
  ⟨rfl, rfl⟩

/-- `enum E { A(bool, u16), B(u16), C(u8, !) }` with a direct `u8` tag at 0. The
payload fields are at bytes 1 and 2. -/
noncomputable def upEnumTy : MirTy :=
  .adtEnum ⟨301, 4, 1, .i8, false, [0, 1, 2], 0, .i8, false, 0, 2, .direct⟩
    [.struct_ ⟨302, 4, 1, [1, 2]⟩ [.bool, .int .i16 false],
     .struct_ ⟨303, 4, 1, [2]⟩ [.int .i16 false],
     .struct_ ⟨304, 4, 1, [1, 4]⟩ [.int .i8 false, .never]]

/-- `union U { raw: [u8; 4], e: E }`. -/
noncomputable def upUnionTy : MirTy :=
  .union_ ⟨305, 4, 1, [0, 0]⟩ [.array (.int .i8 false) 4, upEnumTy]

/-- `union V { raw: [u8; 8], holder: Holder }`, where `Holder` is
`#[repr(C)] struct Holder { head: [u8; 4], e: E }`. So `e` is at byte 4. -/
noncomputable def upHolderTy : MirTy :=
  .union_ ⟨306, 8, 1, [0, 0]⟩
    [.array (.int .i8 false) 8,
     .struct_ ⟨307, 8, 1, [0, 4]⟩ [.array (.int .i8 false) 4, upEnumTy]]

/-- `enum P { A(&u8, bool) }` with a direct `u8` tag at 0. The reference is at
byte 8 and the `bool` at byte 1. -/
noncomputable def upRefEnumTy : MirTy :=
  .adtEnum ⟨310, 16, 3, .i8, false, [0], 0, .i8, false, 0, 0, .direct⟩
    [.struct_ ⟨311, 16, 3, [8, 1]⟩ [.ref .shared (.int .i8 false), .bool]]

/-- `enum Q { A(fn(), u8) }` with a direct `u8` tag at 0. The function pointer
is at byte 8 and the `u8` at byte 1. -/
noncomputable def upFnEnumTy : MirTy :=
  .adtEnum ⟨312, 16, 3, .i8, false, [0], 0, .i8, false, 0, 0, .direct⟩
    [.struct_ ⟨313, 16, 3, [8, 1]⟩ [.fnPtr 0, .int .i8 false]]

/-- The place of `e` in a `V`. -/
noncomputable def upHolderEnum : List ProjectionElem :=
  [.field 1 (.struct_ ⟨307, 8, 1, [0, 4]⟩
    [.array (.int .i8 false) 4, upEnumTy]), .field 1 upEnumTy]

/-- Four bytes: `tag`, `byte`, and the `u16` 5. -/
noncomputable def upBytes (tag : UInt8) (byte : AllocByte) : List AllocByte :=
  [.init tag none, byte, .init 5 none, .init 0 none]

/-- Allocation 1 holds `bytes`. -/
noncomputable def upMem (bytes : List AllocByte) : MemoryState := {
  allocations := [{ allocId := 1, alignLog2 := 1, mutability := .shared, bytes }]
  nextAllocId := 2
}

/-- Guards `step_v2_adt_mem_downcast_tag`,
`step_v2_adt_mem_downcast_tag_uninit`, `step_v2_adt_mem_downcast_tag_bad_value`,
`step_v2_adt_mem_downcast_tag_invalid`,
`step_v2_adt_mem_downcast_tag_inhabited`, `step_v2_adt_mem_downcast_tag_offset`,
`step_v2_adt_mem_downcast_tag_data`, `step_v2_adt_mem_downcast_tag_align`, and
`step_v2_adt_mem_downcast_tag_kind`: in memory, the tag decides which variant an
enum holds if its payload has no value or an invalid one. The other field of the
payload is at its offset. A field of another variant, of an uninhabited one, of
an enum whose tag names no variant, or of one that is not aligned is
`.unsupported`, because Rust does not look at the tag. The tag is the one of the
enum that the place goes into, and not the bytes at the start of what holds the
enum. An enum with a function pointer has the same rule. One with a reference
needs a valid value as a whole. -/
theorem refute_step_v2_adt_mem_downcast_tag :
    let place := fun bytes base => projectMemoryPlaceV2 (upMem bytes) 1 base
      upEnumTy []
    place (upBytes 0 .uninit) 0 [.downcast 0, .field 1 (.int .i16 false)] =
      .ok (.int .i16 false, 2) ∧
    place (upBytes 0 (.init 7 none)) 0
      [.downcast 0, .field 1 (.int .i16 false)] = .ok (.int .i16 false, 2) ∧
    place (upBytes 0 .uninit) 0 [.downcast 1, .field 0 (.int .i16 false)] =
      .error .unsupported ∧
    place (upBytes 2 (.init 7 none)) 0 [.downcast 2, .field 0 (.int .i8 false)] =
      .error .unsupported ∧
    place (upBytes 3 .uninit) 0 [.downcast 0, .field 1 (.int .i16 false)] =
      .error .unsupported ∧
    place (.uninit :: upBytes 0 .uninit) 1
      [.downcast 0, .field 1 (.int .i16 false)] = .error .unsupported ∧
    projectMemoryPlaceV2 (upMem (upBytes 1 .uninit ++ upBytes 0 .uninit)) 1 0
        upHolderTy []
        (upHolderEnum ++ [.downcast 0, .field 1 (.int .i16 false)]) =
      .ok (.int .i16 false, 6) ∧
    projectMemoryPlaceV2
        { nextAllocId := 2
          allocations := [{ allocId := 1, alignLog2 := 3, mutability := .shared
                            bytes := .init 0 none :: List.replicate 15 .uninit }] }
        1 0 upRefEnumTy []
        [.downcast 0, .field 0 (.ref .shared (.int .i8 false))] =
      .error .unsupported ∧
    projectMemoryPlaceV2
        { nextAllocId := 2
          allocations := [{ allocId := 1, alignLog2 := 3, mutability := .shared
                            bytes := .init 0 none :: List.replicate 15 .uninit }] }
        1 0 upFnEnumTy [] [.downcast 0, .field 1 (.int .i8 false)] =
      .ok (.int .i8 false, 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `step_v2_union_place_length` and `step_v2_union_place_no_prov`: a
place in a union is `.unsupported` if the number of its bytes is wrong or if
one of them has provenance. So is one in a union that the model does not
support, here because of a function pointer. -/
theorem refute_step_v2_union_place :
    let projs := [ProjectionElem.field 1 upEnumTy]
    (unionPlaceV2 upUnionTy (.bytes (upBytes 0 .uninit)) projs).map
        (·.map (·.2.2.2)) = .ok (some (upEnumTy, 0)) ∧
    unionPlaceV2 (.union_ ⟨306, 8, 3, [0, 0]⟩ [.fnPtr 0, upEnumTy])
        (.bytes (upBytes 0 .uninit ++ upBytes 0 .uninit)) projs =
      .error .unsupported ∧
    unionPlaceV2 upUnionTy (.bytes ((upBytes 0 .uninit).take 3)) projs =
      .error .unsupported ∧
    unionPlaceV2 upUnionTy (.bytes (upBytes 0 (.init 1 (some 9)))) projs =
      .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Read `projs` of a local of type `ty` with the value `v`, and return only
the value that this reads. -/
noncomputable def upRead (ty : MirTy) (v : Val) (projs : List ProjectionElem) :
    Except FaultKind (Option Val) :=
  (readPlaceV2 [.unit, ty] [.immediate none, .immediate (some v)]
    MemoryState.empty false ⟨1, projs⟩).map (·.2.1)

/-- Guards `step_v2_union_part_read`, `step_v2_union_part_offset`,
`step_v2_union_part_invalid`, `step_v2_union_part_unsupported`, and
`step_v2_union_part_no_union`: reading an element of an array in a union reads
only the bytes of this element. If they are not a valid value, the result has
none. A place that the model does not support stays `.unsupported`, and one that
goes into no union keeps its fault. This holds by evaluation for every value. -/
theorem refute_step_v2_union_part_read :
    let read := fun i => upRead upUnionTy (.bytes (upBytes 1 .uninit))
      [.field 0 (.array (.int .i8 false) 4), .constantIndex i 4 false]
    read 0 = .ok (some (srU8 1)) ∧ read 1 = .ok none ∧
    read 2 = .ok (some (srU8 5)) ∧
    upRead upUnionTy (.bytes (upBytes 0 (.init 7 none)))
      [.field 1 upEnumTy, .downcast 0, .field 0 .bool] = .ok none ∧
    upRead upUnionTy (.bytes (upBytes 1 (.init 1 (some 9))))
      [.field 0 (.array (.int .i8 false) 4), .constantIndex 0 4 false] =
      .error .unsupported ∧
    upRead seETy (.adtVal 1 (.tuple [seU16 4]))
      [.downcast 0, .field 0 (.int .i32 false)] = .error .undefined ∧
    ∀ v k, readUnionPartV2 seETy v [.downcast 0, .field 0 (.int .i32 false)] k =
      .error k :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- Guard `step_v2_union_place_align`: a union keeps the alignment of the place
that holds it and gives it to its fields. So a field of a packed struct in a
union, or of a union in a packed struct, is read with the alignment of the
packed struct. A field that nothing misaligns has its own alignment. -/
theorem refute_step_v2_union_place_align :
    let word := MirTy.int .i16 false
    let packed (ty : MirTy) := MirTy.struct_ ⟨308, 5, 0, [0, 1]⟩
      [.int .i8 false, ty]
    let inPacked := packed (.array word 2)
    let holdsPacked := MirTy.union_ ⟨309, 6, 1, [0, 0]⟩ [word, inPacked]
    let bytes := .uninit :: (upBytes 1 (.init 0 none) ++ [.uninit])
    underAlignedPlaceAlignV2 (packed upUnionTy)
        [.field 1 upUnionTy, .field 1 upEnumTy] = some 0 ∧
    underAlignedPlaceAlignV2 holdsPacked
        [.field 1 inPacked, .field 1 (.array word 2)] = some 0 ∧
    underAlignedPlaceAlignV2 upHolderTy upHolderEnum = none ∧
    upRead holdsPacked (.bytes bytes)
        [.field 1 inPacked, .field 1 (.array word 2), .constantIndex 1 2 false] =
      .ok (some (.scalar ⟨.i16, false, 5⟩)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `union W { raw: [u8; 8], holder: Holder }`, where `Holder` is
`#[repr(C)] struct Holder { head: [u8; 4], u: U }`. So `u` is at byte 4. -/
noncomputable def upNestedTy : MirTy :=
  .union_ ⟨314, 8, 1, [0, 0]⟩
    [.array (.int .i8 false) 8,
     .struct_ ⟨315, 8, 1, [0, 4]⟩ [.array (.int .i8 false) 4, upUnionTy]]

/-- Guards `step_v2_union_part_read_element`, `step_v2_union_split_element`,
`step_v2_union_split_subslice`, and `step_v2_union_split_field`: the same for a
union in an array, in a subslice of one, in a tuple, in a variant, and in a
struct in another union. The index of an element can be in a local. A place with
a field of the wrong type is `.unsupported`, whether the named type or the type
of the field is a union. -/
theorem refute_step_v2_union_part_read_element :
    let union := Val.bytes (upBytes 1 .uninit)
    let raw := fun i => [ProjectionElem.field 0 (.array (.int .i8 false) 4),
      .constantIndex i 4 false]
    let read := fun ty v place => [1, 2].map fun i =>
      (readPlaceV2 [.unit, ty, .int .isize false]
        [.immediate none, .immediate (some v),
         .immediate (some (.scalar ⟨.isize, false, 1⟩))]
        MemoryState.empty false ⟨1, place ++ raw i⟩).map (·.2.1)
    let part := [Except.ok none, Except.ok (some (srU8 5))]
    let refused := List.replicate 2 (Except.error FaultKind.unsupported)
    let holder := MirTy.struct_ ⟨315, 8, 1, [0, 4]⟩
      [.array (.int .i8 false) 4, upUnionTy]
    let pairTy := MirTy.tuple [.bool, upUnionTy]
    let pair := Val.tuple [.bool true, union]
    read (.array upUnionTy 2) (.array [union, union])
      [.constantIndex 1 2 false] = part ∧
    read (.array upUnionTy 2) (.array [.unit, union]) [.index 2] = part ∧
    read (.array upUnionTy 2) (.array [union, union])
      [.subslice 1 2 false, .constantIndex 0 1 false] = part ∧
    read pairTy pair [.field 1 upUnionTy] = part ∧
    read (.option upUnionTy) (.optionVal (some union))
      [.downcast 1, .field 0 upUnionTy] = part ∧
    read upNestedTy (.bytes (List.replicate 4 .uninit ++ upBytes 1 .uninit))
      [.field 1 holder, .field 1 upUnionTy] = part ∧
    read pairTy pair [.field 0 upUnionTy] = refused ∧
    read pairTy pair [.field 1 (.array (.int .i8 false) 4)] = refused :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-heap single-field vs two-field payload enum for downcast-move guards:
variant 0 has one `u8` field; variant 1 has two `u8` fields. -/
noncomputable def dmPlainEnumTy : MirTy :=
  .adtEnum ⟨91, 4, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨92, 4, 0, [1]⟩ [.int .i8 false],
     .struct_ ⟨93, 4, 0, [1, 2]⟩ [.int .i8 false, .int .i8 false]]

/-- Heap-owning single-field payload enum for downcast-move and rodata-const
guards. -/
noncomputable def dmHeapEnumTy : MirTy :=
  .adtEnum ⟨94, 16, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨95, 16, 3, [1]⟩ [.int .i8 false],
     .struct_ ⟨96, 16, 3, [8]⟩ [.box (.int .i8 false)]]

/-- Guard `step_v2_move_variant_fault`: the model has no verdict about a move of
a field that has no valid value. The enum of the first two moves is in memory.
Its tag names their variant, and only the second field has a value. The same
holds for a move out of another variant than the enum has, or out of an enum
without a value, for which the projection already has no verdict. -/
theorem refute_step_v2_move_variant_fault :
    let move (slot : LocalSlot) (mem : MemoryState) (field : Nat) :=
      (readPlaceV2 [dmPlainEnumTy] [slot] mem true
        ⟨0, [.downcast 1, .field field (.int .i8 false)]⟩).map (·.2.1)
    let half : MemoryState :=
      { nextAllocId := 2
        allocations := [
          { allocId := 1, alignLog2 := 0, mutability := .mut
            bytes := [.init 1 none, .uninit, .init 9 none, .uninit] }] }
    move (.indirect ⟨1, 0⟩) half 0 = .error .unsupported ∧
    move (.indirect ⟨1, 0⟩) half 1 = .ok (some (srU8 9)) ∧
    move (.immediate (some (.adtVal 0 (.tuple [srU8 7])))) .empty 0 =
      .error .unsupported ∧
    move (.immediate none) .empty 0 = .error .unsupported ∧
    move (.immediate (some (.adtVal 1 (.tuple [srU8 7, srU8 9])))) .empty 0 =
      .ok (some (srU8 7)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `step_v2_adt_move_downcast_single_field_only`: moving out of an
immediate payload enum local succeeds for a single-field variant (including on
a heap-owning enum, recording `.movedEnumDiscr`), and leaves the other fields
of a variant that has more than one. -/
theorem refute_step_v2_adt_move_downcast_guards :
    (readPlaceV2 [.unit, dmPlainEnumTy]
        [.immediate none, .immediate (some (.adtVal 0 (.tuple [srU8 7])))]
        MemoryState.empty true
        ⟨1, [.downcast 0, .field 0 (.int .i8 false)]⟩).map (·.2.1) =
      .ok (some (srU8 7)) ∧
    (readPlaceV2 [.unit, dmHeapEnumTy]
        [.immediate none, .immediate (some (.adtVal 0 (.tuple [srU8 7])))]
        MemoryState.empty true
        ⟨1, [.downcast 0, .field 0 (.int .i8 false)]⟩).map (·.2.1) =
      .ok (some (srU8 7)) ∧
    (match readPlaceV2 [.unit, dmPlainEnumTy]
        [.immediate none,
         .immediate (some (.adtVal 1 (.tuple [srU8 7, srU8 9])))]
        MemoryState.empty true
        ⟨1, [.downcast 1, .field 0 (.int .i8 false)]⟩ with
     | .ok (_, moved, locals1, mem1) =>
       match readPlaceV2 [.unit, dmPlainEnumTy] locals1 mem1 true
           ⟨1, [.downcast 1, .field 1 (.int .i8 false)]⟩ with
       | .ok (_, sibling, _, _) => Except.ok (moved, sibling)
       | .error k => Except.error k
     | .error k => Except.error k) =
      .ok (some (srU8 7), some (srU8 9)) :=
  ⟨rfl, rfl, rfl⟩

/-- Local drop/move fixtures for direct `readPlaceV2` refutations (decoupled
from `Step.RvaluesV2` / `Step.CallsTermV2` / `Boundary`). -/
private noncomputable def plDropU8 : MirTy := .int .i8 false
private noncomputable def plDropVec1 : Val := .vec ⟨some 1, 0, .isize⟩ 2 2
private noncomputable def plDropMem : MemoryState :=
  { nextAllocId := 5
    allocations := [
      { allocId := 1, alignLog2 := 0, mutability := .mut,
        bytes := [.init 10 none, .init 20 none], live := true },
      { allocId := 2, alignLog2 := 0, mutability := .mut,
        bytes := [.init 30 none], live := true },
      { allocId := 3, alignLog2 := 0, mutability := .mut,
        bytes := [.init 40 none], live := true }
    ] }
private noncomputable def plStructTy : MirTy :=
  .struct_ ⟨90, 32, 3, [0, 24]⟩ [.vec plDropU8, .int .i32 false]
private noncomputable def plOuterTy : MirTy :=
  .struct_ ⟨92, 40, 3, [32, 0]⟩ [.int .i8 false, plStructTy]
private noncomputable def plSVal : Val :=
  .tuple [plDropVec1, .scalar ⟨.i32, false, BitVec.ofNat 128 9⟩]
private noncomputable def plOptVecTy : MirTy := .option (.vec plDropU8)
private noncomputable def plVariantStructTy : MirTy :=
  .struct_ ⟨93, 32, 3, [0, 24]⟩ [plOptVecTy, .int .i32 false]
private noncomputable def plVariantPayload : Place :=
  ⟨1, [.field 0 plOptVecTy, .downcast 1, .field 0 (.vec plDropU8)]⟩

/-- Guards `step_v2_move_local_field` and
`step_v2_move_local_keeps_promotion`: moving `_1.0` out of a local `S`
promotes `_1` to its stack allocation (`5`) and returns the `Vec`. -/
theorem refute_step_v2_move_local_field :
    (match readPlaceV2 [.unit, plStructTy, .vec plDropU8]
        [.immediate none, .immediate (some plSVal), .immediate none]
        plDropMem true ⟨1, [.field 0 (.vec plDropU8)]⟩ with
     | .ok (ty, ov, locals1, _) =>
       Except.ok (ty, ov, Trusted.MirSemantics.getElem? locals1 1)
     | .error k => Except.error k) =
      Except.ok (.vec plDropU8, some plDropVec1, some (.indirect ⟨5, 0⟩)) :=
  rfl

/-- Guards `step_v2_move_local_deinit` and `step_v2_move_local_downcast_only`:
moving `_1.0` deinitializes the field in memory, so a second move of `_1.0`
faults with `.undefined` rather than duplicating the `Vec`. -/
theorem refute_step_v2_move_local_deinit :
    (match readPlaceV2 [.unit, plStructTy, .vec plDropU8]
        [.immediate none, .immediate (some plSVal), .immediate none]
        plDropMem true ⟨1, [.field 0 (.vec plDropU8)]⟩ with
     | .ok (_, _, locals1, mem1) =>
       match readPlaceV2 [.unit, plStructTy, .vec plDropU8]
           locals1 mem1 true ⟨1, [.field 0 (.vec plDropU8)]⟩ with
       | .ok _ => Except.ok ()
       | .error k => Except.error k
     | .error k => Except.error k) = Except.error .undefined :=
  rfl

/-- Guard `step_v2_move_local_nested`: moving `(_1.1).0` out of a nested
struct local promotes `_1` and returns the inner `Vec`. -/
theorem refute_step_v2_move_local_nested :
    (match readPlaceV2 [.unit, plOuterTy, .vec plDropU8]
        [.immediate none,
         .immediate (some (.tuple [.scalar ⟨.i8, false, 0⟩, plSVal])),
         .immediate none]
        plDropMem true ⟨1, [.field 1 plStructTy, .field 0 (.vec plDropU8)]⟩ with
     | .ok (ty, ov, locals1, _) =>
       Except.ok (ty, ov, Trusted.MirSemantics.getElem? locals1 1)
     | .error k => Except.error k) =
      Except.ok (.vec plDropU8, some plDropVec1, some (.indirect ⟨5, 0⟩)) :=
  rfl

/-- Guard `step_v2_move_local_downcast_keeps_bytes`: moving
`(_1.0 as Some).0` out leaves `o`'s bytes in place, so reading `_1.0`
afterwards is well-defined and still yields `Some`. -/
theorem refute_step_v2_move_local_downcast_keeps_bytes :
    let tys : List MirTy := [.unit, plVariantStructTy, .vec plDropU8]
    let locs : List LocalSlot :=
      [.immediate none,
       .immediate (some (.tuple [.optionVal (some plDropVec1),
         .scalar ⟨.i32, false, BitVec.ofNat 128 9⟩])),
       .immediate none]
    (match readPlaceV2 tys locs plDropMem true plVariantPayload with
     | .ok (_, _, locals1, mem1) =>
       match readPlaceV2 tys locals1 mem1 false ⟨1, [.field 0 plOptVecTy]⟩ with
       | .ok (ty, ov, _, _) => Except.ok (ty, ov)
       | .error k => Except.error k
     | .error k => Except.error k) =
      Except.ok (plOptVecTy, some (.optionVal (some plDropVec1))) :=
  rfl

/-- The `u8` value `n`. -/
noncomputable def mtU8 (n : Nat) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩

/-- `(u8, Option<u8>)`. -/
noncomputable def mtOptTy : MirTy :=
  .tuple [.int .i8 false, .option (.int .i8 false)]

/-- `((u8, u8), u8)`. -/
noncomputable def mtNestTy : MirTy :=
  .tuple [.tuple [.int .i8 false, .int .i8 false], .int .i8 false]

/-- `(u8, Option<[u8; 2]>)`. -/
noncomputable def mtArrTy : MirTy :=
  .tuple [.int .i8 false, .option (.array (.int .i8 false) 2)]

/-- Locals `_0 = ()` and `_1 = v`. -/
noncomputable def mtLocals (v : Val) : List LocalSlot :=
  [.immediate (some .unit), .immediate (some v)]

/-- The variant-field path `(_1.1 as Some).0` of `mtOptTy`, with field `1`
typed `ty1`. -/
noncomputable def mtSomePath (ty1 : MirTy) : Place :=
  { localId := 1,
    projection := [.field 1 ty1, .downcast 1, .field 0 (.int .i8 false)] }

/-- Guard `step_v2_move_tuple_dispatch`: `move ((_1.1 as Some).0)` out of a
tuple local returns the payload. A tuple cannot move to memory, so routing
the move to `moveLocalPlaceV2` would refuse it. -/
theorem refute_step_v2_move_tuple_dispatch :
    readPlaceV2 [.unit, mtOptTy]
        (mtLocals (.tuple [mtU8 3, .optionVal (some (mtU8 5))]))
        MemoryState.empty true (mtSomePath (.option (.int .i8 false))) =
      .ok (.int .i8 false, some (mtU8 5),
        mtLocals (.tuple [mtU8 3, .optionVal (some (mtU8 5))]),
        MemoryState.empty) :=
  rfl

/-- Guard `step_v2_move_tuple_downcast_keeps`: a move through a variant
leaves the tuple as it was (the copy-move reading of `moveLocalPlaceV2`), so
the field enclosing the enum stays readable. Moving the payload of `None`
faults with `.undefined`. -/
theorem refute_step_v2_move_tuple_downcast_keeps :
    (match readPlaceV2 [.unit, mtOptTy]
        (mtLocals (.tuple [mtU8 3, .optionVal (some (mtU8 5))]))
        MemoryState.empty true (mtSomePath (.option (.int .i8 false))) with
     | .ok (_, _, locals1, _) =>
       locals1 = mtLocals (.tuple [mtU8 3, .optionVal (some (mtU8 5))])
     | .error _ => False) ∧
    (match readPlaceV2 [.unit, mtOptTy]
        (mtLocals (.tuple [mtU8 3, .optionVal none]))
        MemoryState.empty true (mtSomePath (.option (.int .i8 false))) with
     | .error .undefined => True
     | _ => False) :=
  ⟨rfl, trivial⟩

/-- Guard `step_v2_move_tuple_requires_downcast`: `move ((_1.0).1)` without a
variant downcast fails closed with `.unsupported` instead of deinitializing
the whole field `_1.0` and falsely faulting sibling sub-fields as
`.undefined`. -/
theorem refute_step_v2_move_tuple_requires_downcast :
    (match readPlaceV2 [.unit, mtNestTy]
        (mtLocals (.tuple [.tuple [mtU8 1, mtU8 2], mtU8 3]))
        MemoryState.empty true
        { localId := 1,
          projection := [.field 0 (.tuple [.int .i8 false, .int .i8 false]),
            .field 1 (.int .i8 false)] } with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_move_tuple_field_or_downcast`: a nested tuple move through
a constant index (`move (((_1.1 as Some).0)[0])`) is not modeled and fails
closed even when the path contains a downcast. -/
theorem refute_step_v2_move_tuple_field_or_downcast :
    (match readPlaceV2 [.unit, mtArrTy]
        (mtLocals (.tuple [mtU8 3, .optionVal (some (.array [mtU8 1, mtU8 2]))]))
        MemoryState.empty true
        { localId := 1,
          projection := [.field 1 (.option (.array (.int .i8 false) 2)),
            .downcast 1, .field 0 (.array (.int .i8 false) 2),
            .constantIndex 0 2 false] } with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_move_tuple_field_type`: a path whose field `1` is typed
`u16`, not the tuple's `Option<u8>`, is refused. -/
theorem refute_step_v2_move_tuple_field_type :
    (match readPlaceV2 [.unit, mtOptTy]
        (mtLocals (.tuple [mtU8 3, .optionVal (some (mtU8 5))]))
        MemoryState.empty true (mtSomePath (.int .i16 false)) with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Recursive payload enum `{ Empty, Rec(Box<Self>) }` used for `.rodata`
active-variant and raw-pointer refutation guards. -/
noncomputable def rodataRecAdtTy : MirTy :=
  .recAdt 900
    (.adtEnum
      ⟨900, 16, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
      [.struct_ ⟨901, 16, 3, []⟩ [],
       .struct_ ⟨902, 16, 3, [8]⟩ [.box (.recSelf 900)]])

/-- Guard `step_v2_rodata_adt_active_variant_data_only`:
`rodataAdtVariantDataOkV2` rejects a recursive enum whose active variant owns
a `Box<Self>`. -/
theorem refute_step_v2_rodata_adt_active_variant_data_only :
    rodataAdtVariantDataOkV2 rodataRecAdtTy
        (.init 1 none :: List.replicate 7 .uninit ++
         [.init 8 none, .init 0 none, .init 0 none, .init 0 none,
          .init 0 none, .init 0 none, .init 0 none, .init 0 none]) = false :=
  rfl

/-- Canary: a heap-free non-recursive payload enum constant whose active
variant holds an `Option<u32>` (`Result<Option<u32>, ()>::Ok(Some(5))`) is
admitted by `rodataAdtVariantDataOkV2` (end-to-end `evalOperandToSlotV2`
decoding is checked in `StepRvaluesRefutations.lean` by
`canary_rodata_adt_option_field_admitted_decode`). -/
theorem canary_rodata_adt_option_field_admitted :
    let resOptTy : MirTy :=
      .adtEnum
        ⟨920, 12, 2, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
        [.struct_ ⟨921, 12, 2, [4]⟩ [.option (.int .i32 false)],
         .struct_ ⟨922, 12, 2, []⟩ []]
    rodataAdtVariantDataOkV2 resOptTy
        [.init 0 none, .uninit, .uninit, .uninit,
         .init 1 none, .init 0 none, .init 0 none, .init 0 none,
         .init 5 none, .init 0 none, .init 0 none, .init 0 none] = true :=
  rfl

/-- Guard `step_v2_rodata_ref_pointee_ok`: evaluating a `.rodataRef` shared
reference to a recursive enum whose active variant owns a `Box<Self>` fails
closed with `.error .unsupported`. -/
theorem refute_step_v2_rodata_ref_pointee_ok :
    (match evalRodataRefConstV2
        (.ref .shared rodataRecAdtTy)
        (.init 1 :: List.replicate 7 .uninit ++
         [.init 8, .init 0, .init 0, .init 0,
          .init 0, .init 0, .init 0, .init 0])
        3 0 none
        [.immediate none] emptyMemory with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_rodata_raw_ptr_data_ty_only`: evaluating a `.rodataRef`
raw pointer to a recursive enum fails closed with `.error .unsupported` even
when the active variant is heap-free. -/
theorem refute_step_v2_rodata_raw_ptr_data_ty_only :
    (match evalRodataRefConstV2
        (.rawPtr .shared rodataRecAdtTy)
        (.init 0 :: List.replicate 15 .uninit)
        3 0 none
        [.immediate none] emptyMemory with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-! ### Discriminant-only moved immediate enums (`LocalSlot.movedEnumDiscr`) -/

/-- Minimal 2-variant direct-tag payload enum `Result<u32, u8>` with
discriminants `0` (`Ok`) and `1` (`Err`). -/
private noncomputable def plMedAdtTy : MirTy :=
  .adtEnum ⟨91, 8, 2, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨910, 8, 2, [4]⟩ [.int .i32 false],
     .struct_ ⟨911, 8, 2, [4]⟩ [.int .i8 false]]

/-- Minimal `Option<u32>` type for downcast-move tests. -/
private noncomputable def plMedOptTy : MirTy := .option (.int .i32 false)

/-- Local list `[isize, Option<u32>, Result<u32, u8>]`. -/
private noncomputable def plMedBodyLocals : List MirTy :=
  [.int .isize true, plMedOptTy, plMedAdtTy]

/-- Value `Some(42_u32)` for `plMedOptTy`. -/
private noncomputable def plMedSomeVal : Val :=
  .optionVal (some (.scalar ⟨.i32, false, BitVec.ofNat 128 42⟩))

/-- Value `Ok(42_u32)` (variant `0`) for `plMedAdtTy`. -/
private noncomputable def plMedOkVal : Val :=
  .adtVal 0 (.tuple [.scalar ⟨.i32, false, BitVec.ofNat 128 42⟩])

/-- Slots with `_1 = .movedEnumDiscr 1` and `_2 = .movedEnumDiscr 0`. -/
private noncomputable def plMedMovedLocals : List LocalSlot :=
  [.immediate none, .movedEnumDiscr 1, .movedEnumDiscr 0]

/-- Guard `step_v2_moved_enum_discr_records_variant`: moving a variant field out
of an immediate `Option` or payload enum records `.movedEnumDiscr vi` instead of
clearing the local to `liveUninitSlot`. -/
theorem refute_step_v2_moved_enum_discr_records_variant :
    readPlaceV2 plMedBodyLocals
        [.immediate none, .immediate (some plMedSomeVal), .immediate (some plMedOkVal)]
        MemoryState.empty true ⟨1, [.downcast 1, .field 0 (.int .i32 false)]⟩ =
      .ok (.int .i32 false, some (.scalar ⟨.i32, false, BitVec.ofNat 128 42⟩),
        [.immediate none, .movedEnumDiscr 1, .immediate (some plMedOkVal)],
        MemoryState.empty) ∧
    readPlaceV2 plMedBodyLocals
        [.immediate none, .immediate (some plMedSomeVal), .immediate (some plMedOkVal)]
        MemoryState.empty true ⟨2, [.downcast 0, .field 0 (.int .i32 false)]⟩ =
      .ok (.int .i32 false, some (.scalar ⟨.i32, false, BitVec.ofNat 128 42⟩),
        [.immediate none, .immediate (some plMedSomeVal), .movedEnumDiscr 0],
        MemoryState.empty) :=
  ⟨rfl, rfl⟩

/-- Guards `step_v2_moved_enum_discr_whole_read_ub` and
`step_v2_moved_enum_discr_downcast_reread_ub`: after a downcast move leaves
`.movedEnumDiscr vi`, any second read or move of the moved variant field or of
the whole local faults with `.undefined` (preventing double-move / aliasing). -/
theorem refute_step_v2_moved_enum_discr_no_reread :
    readPlaceV2 plMedBodyLocals plMedMovedLocals MemoryState.empty false ⟨1, []⟩ =
      .error .undefined ∧
    readPlaceV2 plMedBodyLocals plMedMovedLocals MemoryState.empty true ⟨1, []⟩ =
      .error .undefined ∧
    readPlaceV2 plMedBodyLocals plMedMovedLocals MemoryState.empty false
        ⟨1, [.downcast 1, .field 0 (.int .i32 false)]⟩ =
      .error .undefined ∧
    readPlaceV2 plMedBodyLocals plMedMovedLocals MemoryState.empty true
        ⟨1, [.downcast 1, .field 0 (.int .i32 false)]⟩ =
      .error .undefined ∧
    readPlaceV2 plMedBodyLocals plMedMovedLocals MemoryState.empty false
        ⟨2, [.downcast 0, .field 0 (.int .i32 false)]⟩ =
      .error .undefined ∧
    readPlaceV2 plMedBodyLocals plMedMovedLocals MemoryState.empty true
        ⟨2, [.downcast 0, .field 0 (.int .i32 false)]⟩ =
      .error .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def tbProvIndexAlloc : Allocation :=
  { allocId := 1
    alignLog2 := 3
    mutability := .mut
    bytes := List.replicate 8 (AllocByte.init 0 (some 1))
    live := true }

private noncomputable def tbProvIndexState : StateTb :=
  { frames := []
    nextFrameId := 2
    nextTag := 2
    tbState :=
      miriInitAllocTree
        { frames := [{ frameId := 1, protectedTags := [] }], allocTrees := [] }
        1 1 8
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := ⟨[]⟩
    mem := { nextAllocId := 2, allocations := [tbProvIndexAlloc] } }

/-- Guard `tb_index_proj_rejects_prov`: `tbTouchIndexProjs` rejects an indirect
`usize` index local carrying pointer provenance with `.error .unsupported`. -/
theorem refute_tb_index_proj_rejects_prov :
    tbTouchIndexProjs [.int .isize false] [.indirect ⟨1, 0⟩] tbProvIndexState
        [.index 0] =
      .error .unsupported :=
  rfl

private def tbProvOptAlloc : Allocation :=
  { allocId := 1
    alignLog2 := 0
    mutability := .mut
    bytes := [AllocByte.init 1 (some 1), AllocByte.init 7 none]
    live := true }

private noncomputable def tbProvOptState : StateTb :=
  { frames := []
    nextFrameId := 2
    nextTag := 2
    tbState :=
      miriInitAllocTree
        { frames := [{ frameId := 1, protectedTags := [] }], allocTrees := [] }
        1 1 2
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := ⟨[]⟩
    mem := { nextAllocId := 2, allocations := [tbProvOptAlloc] } }

/-- Guard `tb_downcast_rejects_prov`: `projectMemoryPlaceTb` rejects an
indirect `Option` downcast whose tag byte carries pointer provenance with
`.error .unsupported`. -/
theorem refute_tb_downcast_rejects_prov :
    projectMemoryPlaceTb tbProvOptState 1 (some 1) 0
        (.option (.int .i8 false)) []
        [.downcast 1, .field 0 (.int .i8 false)] =
      .error .unsupported :=
  rfl

/-- `tbProvOptState` with `bytes` in the allocation. -/
private noncomputable def tbBytesState (bytes : List AllocByte) : StateTb :=
  { tbProvOptState with
    mem := { nextAllocId := 2, allocations := [{ tbProvOptAlloc with bytes }] } }

/-- `enum Two { A(u8), B(u8) }`. -/
private noncomputable def tbTwoTy : MirTy :=
  .adtEnum ⟨25, 2, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨26, 2, 0, [1]⟩ [.int .i8 false],
      .struct_ ⟨27, 2, 0, [1]⟩ [.int .i8 false]]

/-- Guards `tb_downcast_other_variant`, `tb_downcast_no_variant`,
`tb_downcast_option_none`, and `tb_downcast_option_uninit`: going into a variant
reads no tag in Rust. So `projectMemoryPlaceTb` has no verdict if the tag names
another variant, if no variant has the tag, or if the tag has no value. -/
theorem refute_tb_downcast_tag_no_verdict :
    let u8Ty : MirTy := .int .i8 false
    let go (ty : MirTy) (vi : Nat) (tag : AllocByte) :=
      match projectMemoryPlaceTb (tbBytesState [tag, .init 9 none]) 1 (some 1) 0
          ty [] [.downcast vi, .field 0 u8Ty] with
      | .ok (_, off, _) => Except.ok off
      | .error k => .error k
    go tbTwoTy 0 (.init 1 none) = .error .unsupported ∧
    go tbTwoTy 0 (.init 7 none) = .error .unsupported ∧
    go tbTwoTy 0 .uninit = .error .unsupported ∧
    go tbTwoTy 1 (.init 1 none) = .ok 1 ∧
    go (.option u8Ty) 1 (.init 0 none) = .error .unsupported ∧
    go (.option u8Ty) 1 .uninit = .error .unsupported ∧
    go (.option u8Ty) 1 (.init 1 none) = .ok 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `struct Flag(Option<bool>)`. -/
private noncomputable def sqStructTy : MirTy :=
  .struct_ ⟨21, 1, 0, [0]⟩ [.option .bool]

/-- `enum Flags { A(Option<bool>), B(u8, Option<()>) }`. -/
private noncomputable def sqEnumTy : MirTy :=
  .adtEnum ⟨22, 4, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨23, 4, 0, [1]⟩ [.option .bool],
      .struct_ ⟨24, 4, 0, [1, 2]⟩ [.int .i8 false, .option .unit]]

/-- Guards `step_v2_seq_payload_bool`, `step_v2_seq_payload_unit`,
`step_v2_seq_payload_deref`, `step_v2_seq_payload_indirect`,
`step_v2_seq_payload_moved_struct`, `step_v2_seq_payload_tuple`,
`step_v2_seq_payload_unreached`, `step_v2_seq_move`,
`step_v2_seq_move_in_memory`, `step_v2_seq_move_sibling`, and
`step_v2_seq_move_dead`: only the sequential model reads the payload of an
`Option<bool>` or `Option<()>` in memory, or moves out of a variant in memory.
Every model reads both in a local, and faults before it gets to the payload if
the enum around it is in no allocation. -/
theorem refute_operand_only_sequential :
    let mem : MemoryState :=
      { nextAllocId := 2
        allocations := [{
          allocId := 1, alignLog2 := 0, mutability := .mut, live := true
          bytes := [.init 1 none, .init 1 none, .init 1 none, .uninit] }] }
    let opt := MirTy.option .bool
    let ptr : LocalSlot := .immediate (some (.ptr ⟨some 1, 0, .isize⟩))
    let some1 : Val := .optionVal (some (.bool true))
    let bool : List ProjectionElem := [.downcast 1, .field 0 .bool]
    let only (ty : MirTy) (slot : LocalSlot) (projs : List ProjectionElem)
        (op : Place → Operand) : Bool :=
      operandOnlySequentialV2 [ty] [slot] mem (op ⟨0, projs⟩)
    only (.ref .shared opt) ptr (.deref :: bool) .copy = true ∧
    only (.ref .shared (.option .unit)) ptr
      [.deref, .downcast 1, .field 0 .unit] .copy = true ∧
    only opt (.indirect ⟨1, 0⟩) bool .copy = true ∧
    only opt (.immediate (some some1)) bool .copy = false ∧
    only sqStructTy (.immediate (some (.tuple [some1]))) (.field 0 opt :: bool)
      .move = true ∧
    only sqStructTy (.immediate (some (.tuple [some1]))) (.field 0 opt :: bool)
      .copy = false ∧
    only (.tuple [opt, .bool]) (.immediate (some (.tuple [some1, .bool true])))
      (.field 0 opt :: bool) .move = false ∧
    only sqEnumTy (.indirect ⟨1, 0⟩)
      [.downcast 1, .field 1 (.option .unit), .downcast 1, .field 0 .unit]
      .copy = true ∧
    only sqEnumTy (.indirect ⟨2, 0⟩) (.downcast 0 :: .field 0 opt :: bool)
      .copy = false ∧
    only (.option (.int .i8 false)) (.indirect ⟨1, 0⟩)
      [.downcast 1, .field 0 (.int .i8 false)] .move = true ∧
    only opt (.immediate (some some1)) bool .move = false ∧
    only sqEnumTy (.immediate (some (.adtVal 1 (.tuple [srU8 7, .optionVal none]))))
      [.downcast 1, .field 0 (.int .i8 false)] .move = true ∧
    only opt .dead bool .move = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def tbMoveDeinitAlloc : Allocation :=
  { allocId := 1
    alignLog2 := 0
    mutability := .mut
    bytes := [AllocByte.init 7 none]
    live := true }

private noncomputable def tbMoveDeinitState : StateTb :=
  { frames := []
    nextFrameId := 2
    nextTag := 3
    tbState := {
      frames := [{ frameId := 1, protectedTags := [(1, 2)] }]
      allocTrees := [{
        allocId := 1
        tree := [
          { tag := 1, parent := none, children := [2] },
          { tag := 2, parent := some 1, children := [] }
        ]
        segments := [{
          offset := 0
          size := 1
          entries := [
            { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
            { tag := 2, loc := { perm := .reservedFrz false, accessed := true, sifa := .none } }
          ]
        }]
      }]
    }
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := ⟨[]⟩
    mem := { nextAllocId := 2, allocations := [tbMoveDeinitAlloc] } }

/-- Guard `tb_move_deinit_writes`: moving out of an `.indirect` local emits a
Tree Borrows `.write` access for deinitialization, trapping foreign-write UB on
a protected `.reservedFrz false` child tag. -/
theorem refute_tb_move_deinit_writes :
    readPlaceTb [.int .i8 false] [.indirect ⟨1, 0⟩] [.none] tbMoveDeinitState
        true ⟨0, []⟩ =
      .error .undefined :=
  rfl

/-- Guard `tb_place_store_is_write`: a store to a place in memory writes its
bytes, which only the protected tag 2 permits here. The new value in
`Option::get_or_insert_with` is stored like this. -/
theorem refute_tb_place_store :
    let store (tag : Nat) := storeIndirectTb tbMoveDeinitState (.int .i8 false)
      ⟨1, 0⟩ (some tag) (srU8 9) .none
    store 1 = .error .undefined ∧
      (match store 2 with | .ok _ => true | .error _ => false) = true :=
  ⟨rfl, rfl⟩


/-- A write through the protected tag itself can succeed. Deallocation
through that tag must still respect the live protector. -/
theorem refute_page_plan_deallocation :
    let st := tbMoveDeinitState
    (match tbAccessMem st (some 1) (some 2) 0 1 .write with
      | .ok _ => true
      | _ => false) = true ∧
    tbDeallocationAccess st 1 (some 2) 1 = .error .undefined :=
  ⟨rfl, rfl⟩

/-- `struct Word<'a>(&'a mut u64)`. -/
private noncomputable def tbWordTy : MirTy :=
  .struct_ ⟨11, 8, 3, [0]⟩ [.ref .mut (.int .i64 false)]

/-- Allocation 1 refers to the `Word` 2, whose reference leads to the `u64` 3.
There are no borrow trees: the steps below are refused before they look for
one. -/
private noncomputable def tbStoredRefState : StateTb :=
  let slot (aid target : AllocId) : Allocation :=
    { allocId := aid, alignLog2 := 3, mutability := .mut, live := true
      bytes := List.replicate 8 (.init 0 (some target)) }
  { frames := []
    nextFrameId := 1
    nextTag := 1
    tbState := { frames := [], allocTrees := [] }
    memTags := []
    allocRootTags := []
    callerMem := ⟨[]⟩
    mem := { nextAllocId := 4, allocations := [slot 1 2, slot 2 3, slot 3 3] } }

/-- Guards `ref_holders_tb_read`, `ref_holders_tb_read_type`, and
`ref_holders_tb_read_raw`: Tree Borrows does not take over the rules by which
the sequential model follows stored references. It refuses to read `*p` of type
`&Word<'_>`, whether `p` is a reference or a raw pointer. -/
theorem refute_tb_ref_holder_places :
    readPlaceTb [.ref .mut (.ref .shared tbWordTy)]
      [.immediate (some (.ptr ⟨some 1, 0, .isize⟩))] [.ptrTag (some 1)]
      tbStoredRefState false ⟨0, [.deref]⟩ = .error .unsupported ∧
    derefReadsRefHolderTb [.deref] (.rawPtr .mut (.ref .shared tbWordTy)) = true :=
  ⟨rfl, rfl⟩

/-- Guards `ref_holders_tb_read_fault`, `ref_holders_tb_read_hidden`,
`ref_holders_tb_unfollowed`, `ref_holders_tb_unfollowed_enum`, and
`ref_holders_tb_unfollowed_struct`: a read of `*p` is undefined behavior if `p`
is not valid. The sequential model follows the references in
`enum Either<'a> { A, B(&'a mut u64) }` and in
`struct Start<'a>(Bound<&'a [u8]>)`, and Tree Borrows has no check for a
reference to one of them. So the read of such a reference is unsupported whether
that one is valid or not. One to a `Word` that is not valid is undefined
behavior in both models. -/
theorem refute_tb_ref_enum_places :
    let enum (id : Nat) (discriminants : List Nat) (variants : List (List MirTy)) : MirTy :=
      .adtEnum ⟨id, 24, 3, .isize, true, discriminants, 0, .i8, false, 0, 1, .direct⟩
        (variants.map fun fs => .struct_ ⟨id + 1, 24, 3, fs.map fun _ => 8⟩ fs)
    let either := enum 12 [0, 1] [[], [.ref .mut (.int .i64 false)]]
    let key : MirTy := .ref .shared (.slice (.int .i8 false))
    let start : MirTy := .struct_ ⟨16, 24, 3, [0]⟩ [enum 14 [0, 1, 2] [[key], [key], []]]
    let read (ty : MirTy) (p target : AllocId) := readPlaceTb [.ref .mut (.ref .shared ty)]
      [.immediate (some (.ptr ⟨some p, 0, .isize⟩))] [.ptrTag (some 1)]
      { tbStoredRefState with
        mem := {
          nextAllocId := 4
          allocations := [
            { allocId := 1, alignLog2 := 3, mutability := .mut
              bytes := List.replicate 8 (.init 0 (some target)) },
            { allocId := 2, alignLog2 := 3, mutability := .mut
              bytes := .init 0 none :: List.replicate 23 .uninit }] } }
      false ⟨0, [.deref]⟩
    read either 1 2 = .error .unsupported ∧
    read either 1 3 = .error .unsupported ∧
    read either 3 2 = .error .undefined ∧
    read start 1 3 = .error .unsupported ∧
    read tbWordTy 1 3 = .error .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Canary: by its own rules, Tree Borrows reads `*p` of type `&u64` or of any
integer type and `(*p).0` of type `&Word<'_>`, and an `Option<Box<u64>>` may
have an address. -/
theorem canary_tb_ref_holder_places :
    (∀ w s, derefReadsRefHolderTb [.deref] (.ref .shared (.int w s)) = false) ∧
    derefReadsRefHolderTb [.deref] (.ref .mut (.ref .shared (.int .i64 false))) =
      false ∧
    derefReadsRefHolderTb [.deref, .field 0 (.ref .shared tbWordTy)]
      (.ref .shared (.struct_ ⟨12, 8, 3, [0]⟩ [.ref .shared tbWordTy])) = false ∧
    (match promoteLocalToMemoryTb [.option (.box (.int .i64 false))]
        [.immediate (some (.optionVal none))] [.none] tbStoredRefState 0 with
      | .ok _ => true
      | .error _ => false) = true :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

/-- Allocation 1 is a `u8`, 2 points to 1, 3 to 2, and 4 to no allocation. -/
private noncomputable def loadedRefMem : MemoryState :=
  let slot (aid target : AllocId) : Allocation :=
    { allocId := aid, alignLog2 := 3, mutability := .shared
      bytes := List.replicate 8 (.init 0 (some target)) }
  { nextAllocId := 6
    allocations := [
      { allocId := 1, alignLog2 := 0, mutability := .shared
        bytes := [.init 5 none] },
      slot 2 1, slot 3 2, slot 4 5] }

/-- Guard `ref_holders_load_fault`: a load of a reference is undefined behavior
if the reference is invalid. If the model has no check for the place that it
points to, here a raw pointer, the load is unsupported. -/
theorem refute_loaded_ref_fault :
    let load (aid : AllocId) (ty : MirTy) : Except FaultKind Val :=
      match readPlaceV2 [.ref .shared (.ref .shared ty)]
          [.immediate (some (.ptr ⟨some aid, 0, .isize⟩))] loadedRefMem false
          ⟨0, [.deref]⟩ with
      | .ok (_, some v, _, _) => .ok v
      | .ok _ => .error .unsupported
      | .error k => .error k
    load 2 (.int .i8 false) = .ok (.ptr ⟨some 1, 0, .isize⟩) ∧
    load 4 (.int .i8 false) = .error .undefined ∧
    load 3 (.rawPtr .shared (.int .i8 false)) = .error .unsupported :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `tb_move_variant_without_tree` and `tb_copy_payload_in_memory`: Tree
Borrows refuses plain variant moves without a checked allocation tree.
This includes the plain enum below before and after promotion and the
`Option<bool>` of a struct. It does not copy the
payload of an `Option<bool>` in memory either, and refuses that before it reads
the tag of the enum around it, which is undefined here because the allocation
has no tree. -/
theorem refute_tb_move_variant_without_tree :
    readPlaceTb [dmPlainEnumTy]
        [.immediate (some (.adtVal 1 (.tuple [srU8 7, srU8 9])))] [.none]
        tbMoveDeinitState true
        ⟨0, [.downcast 1, .field 0 (.int .i8 false)]⟩ =
      .error .unsupported ∧
    readPlaceTb [dmPlainEnumTy] [.indirect ⟨2, 0⟩] [.none]
        { tbMoveDeinitState with
          mem := {
            nextAllocId := 3
            allocations := [{
              allocId := 2, alignLog2 := 0, mutability := .mut, live := true
              bytes := [.init 1 none, .init 7 none, .init 9 none, .uninit] }] } }
        true ⟨0, [.downcast 1, .field 0 (.int .i8 false)]⟩ =
      .error .unsupported ∧
    readPlaceTb [sqStructTy] [.immediate (some (.tuple [.optionVal (some (.bool true))]))]
        [.none] tbMoveDeinitState true
        ⟨0, [.field 0 (.option .bool), .downcast 1, .field 0 .bool]⟩ =
      .error .unsupported ∧
    readPlaceTb [sqEnumTy] [.indirect ⟨2, 0⟩] [.none]
        { tbMoveDeinitState with
          mem := {
            nextAllocId := 3
            allocations := [{
              allocId := 2, alignLog2 := 0, mutability := .mut, live := true
              bytes := [.init 0 none, .init 1 none, .uninit, .uninit] }] } }
        false ⟨0, [.downcast 0, .field 0 (.option .bool), .downcast 1, .field 0 .bool]⟩ =
      .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem refute_m2_constructor_move :
    let slice := MirTy.ref .shared (.slice (.int .i8 false))
    let pair := MirTy.struct_ ⟨30064771072, 32, 3, [0, 16]⟩ [slice, slice]
    let v := Val.vec ⟨none, 8, .isize⟩ 0 0
    let read := fun mv => readPlaceV2 [.vec pair] [.immediate (some v)]
      entryMemory mv ⟨0, []⟩
    read true = .ok (.vec pair, some v, [.immediate none], entryMemory) ∧
    read false = .error .unsupported :=
  ⟨rfl, rfl⟩

/-- A stored option can release the entire range. Neither individual
endpoint nor an unrelated, heap-free payload is a supported move.
An enum with a heap owner still uses the stored-variant rule. -/
theorem refute_m2_stored_variant :
    let slot := LocalSlot.indirect ⟨1, 0⟩
    let word := MirTy.int .isize false
    let opt := MirTy.adtEnum ⟨97, 24, 3, .isize, true, [0, 1], 0, .i64, false, 0, 1, .direct⟩
      [.struct_ ⟨98, 24, 3, []⟩ [], .struct_ ⟨99, 24, 3, [8]⟩ [.range word]]
    let take := fun t tail => storedVariantMoveV2 t slot
      (.downcast 1 :: .field 0 (.range word) :: tail)
    take opt [] = true ∧ take opt [.field 0 word] = false ∧
    storedVariantMoveV2 dmPlainEnumTy slot [.downcast 1, .field 0 (.int .i8 false)] = false ∧
    storedVariantMoveV2 dmHeapEnumTy slot [.downcast 1, .field 0 (.box (.int .i8 false))] = true :=
  ⟨rfl, rfl, rfl, rfl⟩

-- A borrowed plan can move the range after promotion. Extend the
-- protected reservation from the one-byte test to the full 24-byte
-- enum. Reading its tag is allowed, deinitializing the payload is not.
private noncomputable def storedRangeMove (protect : Bool) :
    Except FaultKind (Option Val × TbTagVal × Except FaultKind (Option Val) ×
      List MemPtrTag) :=
  let word := MirTy.int .isize false
  let opt := MirTy.adtEnum ⟨97, 24, 3, .isize, true, [0, 1], 0, .i64, false, 0, 1, .direct⟩
    [.struct_ ⟨98, 24, 3, []⟩ [], .struct_ ⟨99, 24, 3, [8]⟩ [.range word]]
  let slot := LocalSlot.immediate (some (.adtVal 1 (.tuple [.range 3 8])))
  let st : StateTb :=
    { frames := [], nextFrameId := 1, nextTag := 1
      tbState := { frames := [], allocTrees := [] }
      memTags := [], allocRootTags := [], mem := MemoryState.empty }
  match promoteLocalToMemoryTb [opt] [slot] [.none] st 0 with
  | .error k => .error k
  | .ok (_, mp, ls, ts, s) =>
    let tree := tbMoveDeinitState.tbState
    let guarded := { tree with allocTrees := tree.allocTrees.map fun a =>
      { a with segments := a.segments.map fun v => { v with size := 24 } } }
    let use := if protect then { s with tbState := guarded, nextTag := 3 } else s
    let src : Place := ⟨0, [.downcast 1, .field 0 (.range word)]⟩
    (readPlaceTb [opt] ls ts use true src).map fun (_, v, tv, _, _, out) =>
      (v, tv, loadIndirectV2 out.mem opt mp, out.memTags)

theorem refute_m2_stored_range_tb :
    storedRangeMove false =
      .ok (some (.range 3 8), .none, .ok (some (.adtVal 1 (.tuple [.range 3 8]))), []) ∧
    storedRangeMove true = .error .undefined :=
  ⟨rfl, rfl⟩

-- The moved pointer takes its tag with it. Keep the other pointer's
-- tag in the slot and preserve the whole encoding, including the tag
-- of the active variant. Observing the backing bytes here does not
-- authorize the program to use the moved field again.
private noncomputable def storedOwnerTy : MirTy :=
  let owner := MirTy.box (.int .i8 false)
  .adtEnum ⟨100, 24, 3, .isize, true, [0, 1], 0, .i64, false, 0, 1, .direct⟩
    [.struct_ ⟨101, 24, 3, []⟩ [], .struct_ ⟨102, 24, 3, [8, 16]⟩ [owner, owner]]

private def storedOwner (i : Nat) : Val := .boxPtr ⟨some i, 0, .isize⟩ none

private def storedPair : Val := .adtVal 1 (.tuple [storedOwner 2, storedOwner 3])

private noncomputable def storedOwnerMove :
    Except FaultKind (Option Val × TbTagVal × Except FaultKind (List AllocByte) ×
      List MemPtrTag) :=
  let st : StateTb :=
    { frames := [], nextFrameId := 1, nextTag := 4
      tbState := { frames := [], allocTrees := [] }
      memTags := [], allocRootTags := [], mem := MemoryState.empty }
  let tags := TbTagVal.some (.seq [.ptrTag (some 2), .ptrTag (some 3)])
  match promoteLocalToMemoryTb [storedOwnerTy]
      [.immediate (some storedPair)] [tags] st 0 with
  | .error k => .error k
  | .ok (_, mp, ls, ts, s) =>
    let src : Place := ⟨0, [.downcast 1, .field 0 (.box (.int .i8 false))]⟩
    (readPlaceTb [storedOwnerTy] ls ts s true src).map fun (_, v, tv, _, _, out) =>
      (v, tv, readBytes out.mem mp 24 3, out.memTags)

theorem refute_m2_stored_owner_tags :
    storedOwnerMove = .ok (some (storedOwner 2), .ptrTag (some 2),
      encodeValV2 profileV2TargetEndian storedOwnerTy storedPair, [⟨1, 16, 3⟩]) :=
  rfl

/-- Allocation 2, which is dead, has two bytes. -/
private noncomputable def esMem : MemoryState :=
  { allocations := [⟨2, 0, .mut, [.init 1 none, .init 1 none], false⟩]
    nextAllocId := 3 }

private noncomputable def esLocals : List LocalSlot :=
  [.immediate none, .immediate (some (.ptr ⟨some 2, 0, .isize⟩))]

/-- `(*p)[1]` for a `p` in local 1. -/
private noncomputable def esSecond : Place :=
  ⟨1, [.deref, .constantIndex 1 2 false]⟩

private noncomputable def esFault {α : Type} : Except FaultKind α → Option FaultKind
  | .ok _ => none
  | .error k => some k

/-- Guards `empty_spans_offset`, `empty_spans_element`, and
`empty_spans_read_place`: an offset to a place of zero bytes in a dead
allocation, and a read of one, have no verdict, because Rust accepts both. -/
theorem refute_empty_span_read_place :
    let byte := MirTy.int .i8 false
    let element (elem : MirTy) :=
      sliceElemAddrV2 esMem elem ⟨some 2, 0, .isize⟩ 1 [.constantIndex 0 1 false]
    let read (elem : MirTy) :=
      readPlaceV2 [.unit, .ref .shared (.array elem 2)] esLocals esMem false
        esSecond
    let back := evalPtrOffsetV2 esMem 0 ⟨some 2, 0, .isize⟩
      (.scalar ⟨.isize, true, BitVec.ofNat 128 18446744073709551615⟩)
    esFault (element .unit) = some .unsupported ∧
    esFault (element byte) = some .undefined ∧
    esFault back = some .unsupported ∧
    esFault (read .unit) = some .unsupported ∧
    esFault (read byte) = some .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `empty_spans_offset_unknown`, `empty_spans_element_unknown`, and
`empty_spans_read_place_unknown`: the same if no allocation has the
identifier. -/
theorem refute_empty_span_unknown_place :
    let byte := MirTy.int .i8 false
    let element (elem : MirTy) :=
      sliceElemAddrV2 esMem elem ⟨some 9, 0, .isize⟩ 1 [.constantIndex 0 1 false]
    let read (elem : MirTy) :=
      readPlaceV2 [.unit, .ref .shared (.array elem 2)]
        [.immediate none, .immediate (some (.ptr ⟨some 9, 0, .isize⟩))] esMem false
        esSecond
    let back (size : Nat) := evalPtrOffsetV2 esMem size ⟨some 9, 0, .isize⟩
      (.scalar ⟨.isize, true, BitVec.ofNat 128 18446744073709551615⟩)
    esFault (element .unit) = some .unsupported ∧
    esFault (element byte) = some .undefined ∧
    esFault (back 0) = some .unsupported ∧
    esFault (back 1) = some .undefined ∧
    esFault (read .unit) = some .unsupported ∧
    esFault (read byte) = some .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end GuardMutation
