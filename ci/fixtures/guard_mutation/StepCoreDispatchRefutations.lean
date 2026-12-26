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
import Trusted.MirSemantics.Step.CoreDispatchV2
import StepCoreDispatchSanity

/-!
# Leaf Guard Refutations for `Trusted.MirSemantics.Step.CoreDispatchV2`

Direct-call negative refutations decoupled from `Boundary.lean` and
`GuardRefuteBase.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Read-only 2-byte allocation with id `1` holding initialized bytes, for
the `get_unchecked` input-mutability refutations. -/
noncomputable def sharedInit2Mem : MemoryState :=
  { allocations := [{
      allocId := 1
      alignLog2 := 0
      mutability := .shared
      bytes := [.init 0 none, .init 0 none]
      live := true
    }], nextAllocId := 2 }

/-- Guard `step_v2_get_unchecked_range_to_in_mut`: `get_unchecked(..1)` on a
`&mut [u8]` input over a `.shared` allocation faults with `.undefined` even
though the result is `&[u8]`, because the input is validated at its own
mutability. -/
theorem refute_step_v2_get_unchecked_range_to_in_mut :
    (match execCoreCallOp sharedInit2Mem .sliceGetUncheckedRangeTo
        [(.ref .mut (.slice (.int .i8 false)), .slicePtr ⟨some 1, 0, .isize⟩ 2),
          (.rangeTo (.int .isize false), .rangeTo 1)]
        (.ref .shared (.slice (.int .i8 false))) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_get_unchecked_range_from_in_mut`: `get_unchecked(1..)` on a
`&mut [u8]` input over a `.shared` allocation faults with `.undefined` even
though the result is `&[u8]`. -/
theorem refute_step_v2_get_unchecked_range_from_in_mut :
    (match execCoreCallOp sharedInit2Mem .sliceGetUncheckedRangeFrom
        [(.ref .mut (.slice (.int .i8 false)), .slicePtr ⟨some 1, 0, .isize⟩ 2),
          (.rangeFrom (.int .isize false), .rangeFrom 1)]
        (.ref .shared (.slice (.int .i8 false))) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_get_unchecked_range_in_mut`: `get_unchecked(0..1)` on a
`&mut [u8]` input over a `.shared` allocation faults with `.undefined` even
though the result is `&[u8]`. -/
theorem refute_step_v2_get_unchecked_range_in_mut :
    (match execCoreCallOp sharedInit2Mem .sliceGetUncheckedRange
        [(.ref .mut (.slice (.int .i8 false)), .slicePtr ⟨some 1, 0, .isize⟩ 2),
          (.range (.int .isize false), .range 0 1)]
        (.ref .shared (.slice (.int .i8 false))) with
     | .error .undefined => True
     | _ => False) :=
  trivial



/-- Guard `step_v2_get_unchecked_range_from_elem_stride`: `get_unchecked(1..)`
on `&[u16]` advances the slice pointer by `w.byteSize = 2` bytes per element. -/
theorem refute_step_v2_get_unchecked_range_from_elem_stride :
    execCoreCallOp sharedInitU16x2Mem .sliceGetUncheckedRangeFrom
      [(.ref .shared (.slice (.int .i16 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 2),
       (.rangeFrom (.int .isize false), .rangeFrom 1)]
      (.ref .shared (.slice (.int .i16 false))) =
      .ok (.slicePtr ⟨some 1, 2, .isize⟩ 1) :=
  rfl

/-- Guard `step_v2_get_unchecked_range_elem_stride`: `get_unchecked(1..2)`
on `&[u16]` advances the slice pointer by `w.byteSize = 2` bytes per element. -/
theorem refute_step_v2_get_unchecked_range_elem_stride :
    execCoreCallOp sharedInitU16x2Mem .sliceGetUncheckedRange
      [(.ref .shared (.slice (.int .i16 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 2),
       (.range (.int .isize false), .range 1 2)]
      (.ref .shared (.slice (.int .i16 false))) =
      .ok (.slicePtr ⟨some 1, 2, .isize⟩ 1) :=
  rfl

/-- Guard `step_v2_mem_size_of_unsupported_local_ty`: `core::mem::size_of`
rejects `[&u8; 2]` (not `isSupportedV2LocalTy`) as `.unsupported` even though
`layoutOfArrayV2` has pointer layout support. -/
theorem refute_step_v2_mem_size_of_unsupported_local_ty :
    execCoreCallOp MemoryState.empty
      (.memSizeOf (.array (.ref .shared (.int .i8 false)) 2)) []
      (.int .isize false) = .error .unsupported :=
  rfl

/-- Guard `step_v2_mem_size_of_isize_max`: `core::mem::size_of` on
`[u8; 2^63]` (whose `layoutOfTyV2` size is `isize::MAX + 1`) fails closed with
`.unsupported` instead of truncating to an `isize`-wide `usize`, while
`[u8; 4]` still reports `4`. -/
theorem refute_step_v2_mem_size_of_isize_max :
    execCoreCallOp MemoryState.empty
      (.memSizeOf (.array (.int .i8 false) (Nat.pow 2 63))) []
      (.int .isize false) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty
      (.memSizeOf (.array (.int .i8 false) 4)) []
      (.int .isize false) = .ok (.scalar ⟨.isize, false, 4⟩) :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_int_from_le_bytes_array_len`: `intFromLeBytes` rejects a
byte array whose length disagrees with `w.byteSize` as `.unsupported`. -/
theorem refute_step_v2_int_from_le_bytes_array_len :
    execCoreCallOp MemoryState.empty (.intFromLeBytes .i16 false)
      [(.array (.int .i8 false) 1, .array [.scalar ⟨.i8, false, 0x34⟩])]
      (.int .i16 false) = .error .unsupported :=
  rfl

/-- Guard `step_v2_array_eq_dangling_ref`: `CoreCallOp.arrayEq` validates
reference operands via `refValidInMem`, faulting `.undefined` on `&mut [u8; 2]`
over a `.shared` allocation (so skipping validation flips to `.ok true`). -/
theorem refute_step_v2_array_eq_dangling_ref :
    (match execCoreCallOp
        { allocations := [{
            allocId := 1
            alignLog2 := 0
            mutability := .shared
            bytes := [.init 1 none, .init 2 none]
            live := true
          }], nextAllocId := 2 }
        (.arrayEq (.int .i8 false) 2)
        [(.ref .mut (.array (.int .i8 false) 2), .ptr ⟨some 1, 0, .isize⟩),
         (.ref .shared (.array (.int .i8 false) 2), .ptr ⟨some 1, 0, .isize⟩)]
        .bool with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_core_call_partial_eq_ne_routed`:
`execCoreCallOpWithMemOutcome` routes `CoreCallOp.partialEqNe` to
`execCoreCallOp`, so `ne` on two equal `[u8; 2]` values returns `false`
(dropping the route falls through to the `core` contracts, which fault
`.unsupported`). -/
theorem refute_step_v2_core_call_partial_eq_ne_routed :
    (match execCoreCallOpWithMemOutcome
        { allocations := [{
            allocId := 1
            alignLog2 := 0
            mutability := .shared
            bytes := [.init 1 none, .init 2 none]
            live := true
          }], nextAllocId := 2 }
        (.partialEqNe (.array (.int .i8 false) 2))
        [(.ref .shared (.array (.int .i8 false) 2), .ptr ⟨some 1, 0, .isize⟩),
         (.ref .shared (.array (.int .i8 false) 2), .ptr ⟨some 1, 0, .isize⟩)]
        .bool with
     | .ok (.bool false) _ => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_core_panic_abort_ref_valid`:
`validatePanicAbortArgs` re-validates `refValidInMem` on `&str` arguments
passed to `.coreCall .panicAbort`, faulting `.error .undefined` on a dangling
`&str` slice pointer. -/
theorem refute_step_v2_core_panic_abort_ref_valid :
    let danglingStr : Val := .slicePtr ⟨some 99, 0, .isize⟩ 0
    validatePanicAbortArgs MemoryState.empty [(.ref .shared .str, danglingStr)] =
      .error .undefined :=
  rfl

/-- Guard `step_v2_core_panic_abort_non_utf8_unsupported`:
`validatePanicAbortArgs` rejects initialized non-UTF-8 `&str` bytes passed to
`.coreCall .panicAbort` as `.error .unsupported`. -/
theorem refute_step_v2_core_panic_abort_non_utf8_unsupported :
    let badUtf8Mem : MemoryState := {
      nextAllocId := 3
      allocations := [{
        allocId := 2
        bytes := [.init 0xff none]
        alignLog2 := 0
        mutability := .shared
        live := true
      }]
    }
    let badStr : Val := .slicePtr ⟨some 2, 0, .isize⟩ 1
    validatePanicAbortArgs badUtf8Mem [(.ref .shared .str, badStr)] =
      .error .unsupported :=
  rfl

/-- Guard `step_v2_get_unchecked_index_in_mut`: `get_unchecked(idx)` on a
`&mut [u8]` input over a `.shared` allocation faults with `.undefined` even
when returning `&u8`. -/
theorem refute_step_v2_get_unchecked_index_in_mut :
    execCoreCallOp sharedInit2Mem .sliceGetUncheckedIndex
      [(.ref .mut (.slice (.int .i8 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 2),
       (.int .isize false, .scalar ⟨.isize, false, 0⟩)]
      (.ref .shared (.int .i8 false)) = .error .undefined :=
  rfl

/-- Guard `step_v2_get_unchecked_index_oob`: `get_unchecked(idx)` faults with
`.undefined` when `idx >= len`. -/
theorem refute_step_v2_get_unchecked_index_oob :
    execCoreCallOp sharedInit2Mem .sliceGetUncheckedIndex
      [(.ref .shared (.slice (.int .i8 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 2),
       (.int .isize false, .scalar ⟨.isize, false, 2⟩)]
      (.ref .shared (.int .i8 false)) = .error .undefined :=
  rfl

/-- Guard `step_v2_get_unchecked_index_elem_stride`: `get_unchecked(1)` on
`&[u16]` advances the element pointer by `lay.size = 2`. -/
theorem refute_step_v2_get_unchecked_index_elem_stride :
    execCoreCallOp sharedInitU16x2Mem .sliceGetUncheckedIndex
      [(.ref .shared (.slice (.int .i16 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 2),
       (.int .isize false, .scalar ⟨.isize, false, 1⟩)]
      (.ref .shared (.int .i16 false)) =
      .ok (.ptr ⟨some 1, 2, .isize⟩) :=
  rfl

/-- Guard `step_v2_get_unchecked_index_out_elem`: `get_unchecked(0)` on `&[u8]`
returns no `&i8`. -/
theorem refute_step_v2_get_unchecked_index_out_elem :
    execCoreCallOp sharedInit2Mem .sliceGetUncheckedIndex
      [(.ref .shared (.slice (.int .i8 false)),
        .slicePtr ⟨some 1, 0, .isize⟩ 2),
       (.int .isize false, .scalar ⟨.isize, false, 0⟩)]
      (.ref .shared (.int .i8 true)) = .error .unsupported :=
  rfl

/-- Guard `step_v2_usize_unchecked_sub_underflow`: `usize::unchecked_sub(0, 1)`
faults with `.undefined` instead of silently saturating `0 - 1 = 0`. -/
theorem refute_step_v2_usize_unchecked_sub_underflow :
    execCoreCallOp MemoryState.empty .usizeUncheckedSub
      [(.int .isize false, v2UsizeVal 0), (.int .isize false, v2UsizeVal 1)]
      (.int .isize false) = .error .undefined :=
  rfl

/-- Anti-overreach canary: the same `get_unchecked` calls (`RangeTo`,
`RangeFrom`, and `Range`) on a `&[u8]` input over `.shared` succeed. -/
theorem positive_step_v2_get_unchecked_shared_input :
    (match execCoreCallOp sharedInit2Mem .sliceGetUncheckedRangeTo
        [(.ref .shared (.slice (.int .i8 false)),
            .slicePtr ⟨some 1, 0, .isize⟩ 2),
          (.rangeTo (.int .isize false), .rangeTo 1)]
        (.ref .shared (.slice (.int .i8 false))) with
     | .ok _ => True
     | .error _ => False) ∧
    (match execCoreCallOp sharedInit2Mem .sliceGetUncheckedRangeFrom
        [(.ref .shared (.slice (.int .i8 false)),
            .slicePtr ⟨some 1, 0, .isize⟩ 2),
          (.rangeFrom (.int .isize false), .rangeFrom 1)]
        (.ref .shared (.slice (.int .i8 false))) with
     | .ok _ => True
     | .error _ => False) ∧
    (match execCoreCallOp sharedInit2Mem .sliceGetUncheckedRange
        [(.ref .shared (.slice (.int .i8 false)),
            .slicePtr ⟨some 1, 0, .isize⟩ 2),
          (.range (.int .isize false), .range 0 1)]
        (.ref .shared (.slice (.int .i8 false))) with
     | .ok _ => True
     | .error _ => False) :=
  ⟨trivial, trivial, trivial⟩

/-- Guards `step_v2_core_ptr_cast_mutability` and
`step_v2_core_ptr_cast_dst_mutability`: `execCoreCallOp (.ptrCast reqMut)`
forbids `*const T -> *mut U` whether `reqMut` is `.shared` (mismatched
destination) or `.mut` (mismatched argument). -/
theorem refute_step_v2_core_ptr_cast_mutability :
    execCoreCallOp MemoryState.empty (.ptrCast .shared)
      [(.rawPtr .shared (.int .i32 false), .ptr ⟨some 1, 0, .isize⟩)]
      (.rawPtr .mut (.int .i8 false)) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.ptrCast .mut)
      [(.rawPtr .shared (.int .i32 false), .ptr ⟨some 1, 0, .isize⟩)]
      (.rawPtr .mut (.int .i8 false)) = .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guards `step_v2_core_mem_zeroed_dst_ty`,
`step_v2_core_mem_zeroed_unsupported_local_ty`,
`step_v2_core_mem_zeroed_overflow_pair`,
`step_v2_core_mem_zeroed_heap_handle`, and
`step_v2_core_mem_zeroed_invalid_zero_unsupported`: `execCoreCallOp .memZeroed`
rejects mismatched destination types, unsupported local types
(`[*const u8; 2]`), overflow-pair tuples (`(u8, bool)`), heap-handle types
(`Option<Box<u8>>`), and fieldless enums without a zero discriminant
(`#[repr(u8)] enum E { A = 1, B = 2 }`) as `.unsupported`
(not `.undefined`). -/
theorem refute_step_v2_core_mem_zeroed_gates :
    let nonZeroEnumTy : MirTy :=
      .enum ⟨705, .i8, false, .scalar .i8 false, [1, 2]⟩
    let overflowPairTy : MirTy :=
      .tuple [.int .i8 false, .bool]
    execCoreCallOp MemoryState.empty (.memZeroed (.int .i32 false)) []
      (.int .i8 false) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty
      (.memZeroed (.array (.rawPtr .shared (.int .i8 false)) 2)) []
      (.array (.rawPtr .shared (.int .i8 false)) 2) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.memZeroed overflowPairTy) []
      overflowPairTy = .error .unsupported ∧
    execCoreCallOp MemoryState.empty
      (.memZeroed (.option (.box (.int .i8 false)))) []
      (.option (.box (.int .i8 false))) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.memZeroed nonZeroEnumTy) []
      nonZeroEnumTy = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `step_v2_core_mem_size_of_val_pointee_eq` and
`step_v2_core_str_as_bytes_dst_ty`: `execCoreCallOp .memSizeOfVal` rejects a
mismatched argument pointee type even over a valid 4-byte allocation, and
`execCoreCallOp .strAsBytes` requires destination type `&[u8]`. -/
theorem refute_step_v2_core_mem_size_of_val_and_str_as_bytes :
    let mem4 : MemoryState := {
      allocations := [{
        allocId := 1
        alignLog2 := 2
        mutability := .shared
        bytes := List.replicate 4 (.init 0 none)
        live := true
      }]
      nextAllocId := 2
    }
    execCoreCallOp mem4 (.memSizeOfVal (.int .i32 false))
      [(.ref .shared (.int .i8 false), .ptr ⟨some 1, 0, .isize⟩)]
      (.int .isize false) = .error .unsupported ∧
    execCoreCallOp sharedInit2Mem .strAsBytes
      [(.ref .shared .str, .slicePtr ⟨some 1, 0, .isize⟩ 2)]
      (.ref .shared .str) = .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guards `step_v2_core_call_ptr_is_null_oob_bounds` and
`step_v2_core_call_ptr_is_aligned_alloc_align`: `ptrIsNull` fails closed on
out-of-bounds provenance pointers, and `ptrIsAligned` fails closed when
allocation alignment is strictly weaker than pointee alignment. -/
theorem refute_step_v2_raw_ptr_core_call_exec_guards :
    let u8Ty : MirTy := .int .i8 false
    let u32Ty : MirTy := .int .i32 false
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init 1, .init 2, .init 3, .init 4], live := true } ],
        nextAllocId := 2 }
    execCoreCallOp mem (.ptrIsNull .shared u8Ty)
      [(.rawPtr .shared u8Ty, .ptr ⟨some 1, 5, .isize⟩)] .bool =
      .error .unsupported ∧
    execCoreCallOp mem (.ptrIsAligned .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr ⟨some 1, 0, .isize⟩)] .bool =
      .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_core_call_ptr_read_unaligned_no_prov`: under CTFE
`OFFSET_IS_ADDR = false`, `ptrReadUnaligned` fails closed with `.unsupported`
on provenance-bearing pointer bytes for both full `usize` reads
(`leak_ptr_as_zero`) and single-byte `u8` reads (`leak_ptr_byte_by_byte`),
rather than returning `.ok (Val.scalar 0)`. -/
theorem refute_step_v2_ptr_read_unaligned_no_prov :
    let usizeTy : MirTy := .int .isize false
    let u8Ty : MirTy := .int .i8 false
    let ptrBytes : List AllocByte := List.replicate 8 (.init 0 (some 7))
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 3, mutability := .mut,
              bytes := ptrBytes, live := true } ],
        nextAllocId := 2 }
    execCoreCallOp mem (.ptrReadUnaligned .shared usizeTy)
      [(.rawPtr .shared usizeTy, .ptr ⟨some 1, 0, .isize⟩)] usizeTy =
      .error .unsupported ∧
    execCoreCallOp mem (.ptrReadUnaligned .shared u8Ty)
      [(.rawPtr .shared u8Ty, .ptr ⟨some 1, 0, .isize⟩)] u8Ty =
      .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_core_call_ptr_read_unaligned_array_body`: executing in some
body is not enough to read marked bytes. A body with no array reference
refuses both the integer and the integer vector, exactly as the raw call
does. -/
theorem refute_step_v2_ptr_read_unaligned_array_body :
    let u64Ty : MirTy := .int .i64 false
    let vecTy : MirTy := .simd (.int .i64 true) 1 3
    let body : Body :=
      { argumentCount := 1, identity := "raw"
        locals := [u64Ty, .rawPtr .shared u64Ty], basicBlocks := [] }
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 3, mutability := .mut,
              bytes := List.replicate 8 (.init 0 (some 7)), live := true } ],
        nextAllocId := 2 }
    execCoreCallOp mem (.ptrReadUnaligned .shared u64Ty)
      [(.rawPtr .shared u64Ty, .ptr ⟨some 1, 0, .isize⟩)] u64Ty (some body) =
      .error .unsupported ∧
    execCoreCallOp mem (.ptrReadUnaligned .shared vecTy)
      [(.rawPtr .shared vecTy, .ptr ⟨some 1, 0, .isize⟩)] vecTy (some body) =
      .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_core_call_ptr_read_unaligned_integer_only`: a checked
array body reads marked bytes as an integer, but not as the function pointer
that the same bytes encode. -/
theorem refute_step_v2_ptr_read_unaligned_integer_only :
    let u8Ty : MirTy := .int .i8 false
    let u64Ty : MirTy := .int .i64 false
    let fnTy : MirTy := .fnPtr 1
    let arrRef : MirTy := .ref .shared (.array u8Ty 8)
    let sliceRef : MirTy := .ref .shared (.slice u8Ty)
    let body : Body :=
      { argumentCount := 1, identity := "load"
        locals := [u64Ty, arrRef, .rawPtr .shared u64Ty, .rawPtr .shared u8Ty,
          sliceRef, arrRef]
        basicBlocks := [
          { statements := [
              .assign ⟨5, []⟩ (.ref .shared ⟨1, [.deref]⟩),
              .assign ⟨4, []⟩ (.cast .unsize (.move ⟨5, []⟩) sliceRef)]
            terminator := .coreCall (.sliceAsPtr u8Ty) [.move ⟨4, []⟩]
              ⟨3, []⟩ (some 1) .continue_ },
          { statements := []
            terminator := .coreCall (.ptrCast .shared) [.move ⟨3, []⟩]
              ⟨2, []⟩ (some 2) .continue_ },
          { statements := []
            terminator := .coreCall (.ptrReadUnaligned .shared u64Ty)
              [.move ⟨2, []⟩] ⟨0, []⟩ (some 3) .continue_ },
          { statements := [], terminator := .return_ }] }
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := List.replicate 8 (.init 1 (some 1)), live := true } ],
        nextAllocId := 2 }
    execCoreCallOp mem (.ptrReadUnaligned .shared u64Ty)
      [(.rawPtr .shared u64Ty, .ptr ⟨some 1, 0, .isize⟩)] u64Ty (some body) =
      .ok (.scalar ⟨.i64, false, 0x0101010101010101⟩) ∧
    execCoreCallOp mem (.ptrReadUnaligned .shared fnTy)
      [(.rawPtr .shared fnTy, .ptr ⟨some 1, 0, .isize⟩)] fnTy (some body) =
      .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guards `step_v2_core_call_non_null_new_unchecked_null_ub`,
`step_v2_core_call_non_null_null_offset`, and
`step_v2_core_call_non_null_oob_bounds`: `nonNullNewUnchecked` faults
`.undefined` on a null pointer (a provenance-free pointer at offset `0`, as a
thin pointer or as the data pointer of a slice pointer) and fails closed with
`.unsupported` on an out-of-bounds provenance pointer, whose address is
unknown. -/
theorem refute_step_v2_non_null_new_unchecked_guards :
    let u8Ty : MirTy := .int .i8 false
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init 1, .init 2, .init 3, .init 4], live := true } ],
        nextAllocId := 2 }
    execCoreCallOp mem (.nonNullNewUnchecked u8Ty)
      [(.rawPtr .mut u8Ty, .ptr ⟨none, 0, .isize⟩)] (.rawPtr .mut u8Ty) =
      .error .undefined ∧
    execCoreCallOp mem (.nonNullNewUnchecked (.slice u8Ty))
      [(.rawPtr .mut (.slice u8Ty), .slicePtr ⟨none, 0, .isize⟩ 3)]
      (.rawPtr .mut (.slice u8Ty)) =
      .error .undefined ∧
    execCoreCallOp mem (.nonNullNewUnchecked u8Ty)
      [(.rawPtr .mut u8Ty, .ptr ⟨some 1, 5, .isize⟩)] (.rawPtr .mut u8Ty) =
      .error .unsupported ∧
    execCoreCallOp mem (.nonNullNewUnchecked u8Ty)
      [(.rawPtr .mut u8Ty, .ptr ⟨some 99, 0, .isize⟩)] (.rawPtr .mut u8Ty) =
      .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `step_v2_core_mem_align_of_val_pointee_eq`:
`execCoreCallOp .memAlignOfVal` rejects a mismatched argument pointee type even
over a valid 4-byte allocation. -/
theorem refute_step_v2_core_mem_align_of_val :
    let mem4 : MemoryState := {
      allocations := [{
        allocId := 1
        alignLog2 := 2
        mutability := .shared
        bytes := List.replicate 4 (.init 0 none)
        live := true
      }]
      nextAllocId := 2
    }
    execCoreCallOp mem4 (.memAlignOfVal (.int .i32 false))
      [(.ref .shared (.int .i8 false), .ptr ⟨some 1, 0, .isize⟩)]
      (.int .isize false) = .error .unsupported :=
  rfl

/-- Guards `step_v2_core_call_ptr_null_dst_type`,
`step_v2_core_call_ptr_null_supported_pointee`,
`step_v2_core_call_ptr_slice_from_raw_parts_mut_check`, and
`step_v2_core_call_ptr_slice_from_raw_parts_elem_sized_no_ref`: `.ptrNull`
rejects mismatched destination mutability and unsized pointees, and
`.ptrSliceFromRawParts` rejects `*const T -> *mut [T]` upgrades and
non-`isSizedNoRefV2Ty` slice elements. -/
theorem refute_step_v2_ptr_null_and_slice_from_raw_parts_guards :
    let u8Ty : MirTy := .int .i8 false
    let arrTy : MirTy := .array u8Ty 2
    execCoreCallOp MemoryState.empty (.ptrNull .shared u8Ty)
      [] (.rawPtr .mut u8Ty) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.ptrNull .shared (.slice u8Ty))
      [] (.rawPtr .shared (.slice u8Ty)) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.ptrSliceFromRawParts .mut u8Ty)
      [(.rawPtr .shared u8Ty, .ptr ⟨none, 0, .isize⟩),
       (.int .isize false, .scalar ⟨.isize, false, 3⟩)]
      (.rawPtr .mut (.slice u8Ty)) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.ptrSliceFromRawParts .shared arrTy)
      [(.rawPtr .shared arrTy, .ptr ⟨none, 0, .isize⟩),
       (.int .isize false, .scalar ⟨.isize, false, 1⟩)]
      (.rawPtr .shared (.slice arrTy)) = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `step_v2_ptr_offset_neg_branch`, `step_v2_ptr_elem_arith_stride`,
`step_v2_ptr_elem_arith_signedness`, and `step_v2_ptr_byte_arith_wide_meta`:
`ptrOffset` negates negative `isize` counts via `ptrSubInMem`, element-stride
ops scale by `lay.size` and enforce `isize`/`usize` signedness, and
byte-stride ops preserve wide-pointer length metadata. -/
theorem refute_step_v2_ptr_arith_guards :
    let u32Ty : MirTy := .int .i32 false
    let u8Ty : MirTy := .int .i8 false
    let sliceU8Ty : MirTy := .slice u8Ty
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 2, mutability := .mut,
              bytes := List.replicate 8 (.init 0 none), live := true } ],
        nextAllocId := 2 }
    let negOne : ScalarVal :=
      ⟨.isize, true, BitVec.ofNat 128 (Nat.pow 2 64 - 1)⟩
    execCoreCallOp mem (.ptrOffset .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr ⟨some 1, 4, .isize⟩),
       (.int .isize true, .scalar negOne)]
      (.rawPtr .shared u32Ty) = .ok (.ptr ⟨some 1, 0, .isize⟩) ∧
    execCoreCallOp mem (.ptrSub .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr ⟨some 1, 4, .isize⟩),
       (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩)]
      (.rawPtr .shared u32Ty) = .ok (.ptr ⟨some 1, 0, .isize⟩) ∧
    execCoreCallOp mem (.ptrSub .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr ⟨some 1, 4, .isize⟩),
       (.int .isize true, .scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)]
      (.rawPtr .shared u32Ty) = .error .unsupported ∧
    execCoreCallOp mem (.ptrByteAdd .shared sliceU8Ty)
      [(.rawPtr .shared sliceU8Ty, .slicePtr ⟨some 1, 0, .isize⟩ 5),
       (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 2⟩)]
      (.rawPtr .shared sliceU8Ty) = .ok (.slicePtr ⟨some 1, 2, .isize⟩ 5) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `step_v2_core_call_ptr_read_aligned` and
`step_v2_core_call_ptr_read_no_prov`: `ptrRead` rejects misaligned loads as
`.undefined` and fails closed with `.unsupported` on provenance bytes. -/
theorem refute_step_v2_ptr_read_guards :
    let u8Ty : MirTy := .int .i8 false
    let u32Ty : MirTy := .int .i32 false
    let memAligned : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 2, mutability := .mut,
              bytes := [.init 1, .init 2, .init 3, .init 4,
                        .init 5, .init 6, .init 7, .init 8], live := true } ],
        nextAllocId := 2 }
    let memProv : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init 0 (some 7)], live := true } ],
        nextAllocId := 2 }
    execCoreCallOp memAligned (.ptrRead .shared u32Ty)
      [(.rawPtr .shared u32Ty, .ptr ⟨some 1, 1, .isize⟩)] u32Ty =
      .error .undefined ∧
    execCoreCallOp memProv (.ptrRead .shared u8Ty)
      [(.rawPtr .shared u8Ty, .ptr ⟨some 1, 0, .isize⟩)] u8Ty =
      .error .unsupported :=
  ⟨rfl, rfl⟩

private def tbSliceAlloc1 : Allocation :=
  { allocId := 1
    alignLog2 := 0
    mutability := .mut
    bytes := [AllocByte.init 10 none, AllocByte.init 20 none]
    live := true }

private def tbSliceAlloc2 : Allocation :=
  { allocId := 2
    alignLog2 := 0
    mutability := .mut
    bytes := [AllocByte.init 30 none, AllocByte.init 40 none]
    live := true }

private noncomputable def tbTwoAllocState : StateTb :=
  let mem : MemoryState := { nextAllocId := 3, allocations := [tbSliceAlloc1, tbSliceAlloc2] }
  let tb1 := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 2
  let tb2 := miriInitAllocTree tb1 2 2 2
  { frames := []
    nextFrameId := 2
    nextTag := 3
    tbState := tb2
    memTags := []
    allocRootTags := [(1, 1), (2, 2)]
    callerMem := ⟨[tbSliceAlloc1, tbSliceAlloc2]⟩
    mem := mem }

/-- Pointer-offset bytes cannot be interpreted as ordinary integers.
The same bits without provenance are valid. A failing length comparison
never reads the slice elements. -/
theorem refute_page_integer_reads :
    let word := MirTy.int .isize false
    let byte := MirTy.int .i8 false
    let tagged := fun (tag prov : Option Nat) =>
      let a : Allocation :=
        { allocId := 1, alignLog2 := 3, mutability := .mut
          bytes := List.replicate 8 (.init 0 tag) ++ List.replicate 8 (.init 0 prov)
          live := true }
      ({ frames := [], nextFrameId := 2, nextTag := 2
         tbState := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 16
         memTags := [], allocRootTags := [(1, 1)]
         mem := { allocations := [a], nextAllocId := 2 } } : StateTb)
    let st := tagged none
    let run := fun prov op arg ty =>
      (execCoreCallTb { implicitWrites := false } 0 { isFreeze := true }
        (st prov) op [arg] [.ptrTag (some 1)] ty).1
    let ptr := Val.ptr ⟨some 1, 0, .isize⟩
    let next := fun prov =>
      run prov .rangeNext (.ref .mut (.range word), ptr) (.option word)
    let badTag :=
      (execCoreCallTb { implicitWrites := false } 0 { isFreeze := true }
        (tagged (some 1) none) (.optionIsSome word)
        [(.ref .shared (.option word), ptr)] [.ptrTag (some 1)] .bool).1
    let isNone := fun prov =>
      run prov (.optionIsNone word) (.ref .shared (.option word), ptr) .bool
    let arr := fun (n : Nat) prov =>
      let res : MirTy := .adtEnum
        { id := 7103, size := n + 1, alignLog2 := 0
          discrWidth := .isize, discrSigned := true, discriminants := [0, 1]
          tagOffset := 0, tagWidth := .i8, tagSigned := false
          tagValidStart := 0, tagValidEnd := 1, encoding := .direct }
        [.struct_ ⟨7104, n + 1, 0, [1]⟩ [.array byte n],
         .struct_ ⟨7105, n + 1, 0, [1]⟩ [.struct_ ⟨7101, 0, 0, [0]⟩ [.unit]]]
      run prov (.arrayTryFromSlice byte n)
        (.ref .shared (.slice byte), .slicePtr ⟨some 1, 8, .isize⟩ 1) res
    let read := fun prov op dst => run prov op (.ref .shared (.range word), ptr) dst
    read none .rangeLen word = .ok (.scalar ⟨.isize, false, 0⟩) (st none).mem ∧
    read (some 1) .rangeLen word = .fault .unsupported ∧
    read none .rangeClone (.range word) = .ok (.range 0 0) (st none).mem ∧
    read (some 1) .rangeClone (.range word) = .fault .unsupported ∧
    next none = .ok (.optionVal none) (st none).mem ∧
    next (some 1) = .fault .unsupported ∧
    isNone none = .ok (.bool true) (st none).mem ∧
    isNone (some 1) = .ok (.bool true) (st (some 1)).mem ∧
    badTag = .fault .unsupported ∧
    arr 1 none = .ok (.adtVal 0 (.tuple [.array [.scalar ⟨.i8, false, 0⟩]])) (st none).mem ∧
    arr 1 (some 1) = .fault .unsupported ∧
    arr 2 (some 1) = .ok (.adtVal 1 (.tuple [.tuple [.unit]])) (st (some 1)).mem :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Only a successful next writes start. Protecting that field permits
exhaustion but prevents advancement. Protecting end permits both. -/
theorem refute_page_range_next :
    let usize := MirTy.int .isize false
    let state : UInt8 → UInt8 → StateTb := fun lo hi =>
      let word := fun (n : UInt8) => AllocByte.init n none :: List.replicate 7 (.init 0 none)
      let a : Allocation :=
        { allocId := 1, alignLog2 := 3, mutability := .mut,
          bytes := word lo ++ word hi, live := true }
      { frames := [], nextFrameId := 2, nextTag := 2,
        tbState := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 16,
        memTags := [], allocRootTags := [(1, 1)], callerMem := ⟨[a]⟩,
        mem := { allocations := [a], nextAllocId := 2 } }
    let next := fun (st : StateTb) =>
      execCoreCallTb { implicitWrites := false } 0 { isFreeze := true }
        st .rangeNext [(.ref .mut (.range usize), .ptr ⟨some 1, 0, .isize⟩)]
        [.ptrTag (some 1)] (.option usize)
    let nextWithLoan := fun (lo hi : UInt8) (off : UInt64) =>
      match tbBeginTransientSliceCall { implicitWrites := false } { isFreeze := true }
          (state lo hi) (.ref .shared usize) (.ptr ⟨some 1, off, .isize⟩)
          (.ptrTag (some 1)) with
      | .error _ => CoreCallOutcome.fault .unsupported
      | .ok (_, st, _) => (next st).1
    nextWithLoan 2 3 0 = .fault .undefined ∧
    nextWithLoan 2 3 8 = .ok (.optionVal (some (iteratorUsize 2))) (state 3 3).mem ∧
    nextWithLoan 3 3 0 = .ok (.optionVal none) (state 3 3).mem ∧
    nextWithLoan 4 3 0 = .ok (.optionVal none) (state 4 3).mem :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A successful checked range inherits a fresh child tag, usable after
the transient call returns. A reversed range returns no tag. -/
theorem refute_page_slice_get_range_reborrow :
    let u8 : MirTy := .int .i8 false
    let slice := MirTy.ref .shared (.slice u8)
    let opt := MirTy.adtEnum
      { id := 7200, size := 16, alignLog2 := 3, discrWidth := .isize,
        discrSigned := true, discriminants := [0, 1], tagOffset := 0,
        tagWidth := .isize, tagSigned := false, tagValidStart := 0,
        tagValidEnd := 18446744073709551615, encoding := .niche 1 0 0 0 }
      [.struct_ ⟨7201, 16, 3, []⟩ [], .struct_ ⟨7202, 16, 3, [0]⟩ [slice]]
    let get := fun (hi : UInt64) =>
      execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        tbTwoAllocState (.sliceGetRange u8)
        [(slice, .slicePtr ⟨some 1, 0, .isize⟩ 2),
         (.range (.int .isize false), .range 1 hi)] [.ptrTag (some 1), .none] opt
    (match get 2 with
     | (.ok (.adtVal 1 (.tuple [.slicePtr _ 1])) _, .some (.seq [.ptrTag (some 4)]), st) =>
       match tbAccessMem st (some 1) (some 4) 1 1 .read with
       | .ok _ => st.tbState.frames.isEmpty
       | .error _ => false
     | _ => false) = true ∧
    (match get 0 with
     | (.ok (.adtVal 0 (.tuple [])) _, .none, st) => st.tbState.frames.isEmpty
     | _ => false) = true :=
  ⟨rfl, rfl⟩

/-- The shared source must be retagged even on a length mismatch.
Normal and panic returns both release the argument protectors. -/
theorem refute_page_slice_copy_from_slice_source :
    let u8 : MirTy := .int .i8 false
    let copy := fun (len : UInt64) (src : Option Nat) =>
      execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        tbTwoAllocState (.sliceCopyFromSlice u8)
        [(.ref .mut (.slice u8), .slicePtr ⟨some 2, 0, .isize⟩ 2),
         (.ref .shared (.slice u8), .slicePtr ⟨some 1, 0, .isize⟩ len)]
        [.ptrTag (some 2), .ptrTag src] .unit
    (match copy 1 none with | (.fault .undefined, _, _) => true | _ => false) = true ∧
    (match copy 1 (some 1) with
     | (.panicked, _, st) => st.tbState.frames.isEmpty
     | _ => false) = true ∧
    (match copy 2 (some 1) with
     | (.ok .unit m, _, st) =>
       match readBytes m ⟨2, 0⟩ 2 0 with
       | .ok [.init 10 none, .init 20 none] => st.tbState.frames.isEmpty
       | _ => false
     | _ => false) = true :=
  ⟨rfl, rfl, rfl⟩

/-- With implicit writes off, only the explicit destination write
conflicts with the shared protector on the second byte. -/
theorem refute_page_slice_copy_within_write :
    let u8 : MirTy := .int .i8 false
    let move := fun (st : StateTb) =>
      execCoreCallTb { implicitWrites := false } 0 { isFreeze := true }
        st (.sliceCopyWithin u8)
        [(.ref .mut (.slice u8), .slicePtr ⟨some 1, 0, .isize⟩ 2),
         (.range (.int .isize false), .range 0 1),
         (.int .isize false, .scalar ⟨.isize, false, 1⟩)]
        [.ptrTag (some 1), .none, .none] .unit
    (match move tbTwoAllocState with
     | (.ok .unit m, _, st) =>
       match readBytes m ⟨1, 0⟩ 2 0 with
       | .ok [.init 10 none, .init 10 none] => st.tbState.frames.isEmpty
       | _ => false
     | _ => false) = true ∧
    (match tbBeginTransientSliceCall { implicitWrites := false } { isFreeze := true }
        tbTwoAllocState (.ref .shared (.slice u8)) (.slicePtr ⟨some 1, 1, .isize⟩ 1)
        (.ptrTag (some 1)) with
     | .error _ => false
     | .ok (_, st, _) =>
       match move st with | (.fault .undefined, _, _) => true | _ => false) = true :=
  ⟨rfl, rfl⟩

/-- One element of 24 bytes in allocation `1`, which holds an empty `Vec<u8>`:
capacity `0`, the dangling pointer `1`, and length `0`. -/
private noncomputable def tbVecSliceState : StateTb :=
  let zeros (n : Nat) : List AllocByte := List.replicate n (.init 0 none)
  let a : Allocation :=
    { allocId := 1, alignLog2 := 3, mutability := .mut,
      bytes := zeros 8 ++ (.init 1 none :: zeros 15), live := true }
  { frames := []
    nextFrameId := 2
    nextTag := 2
    tbState := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 24
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := ⟨[a]⟩
    mem := { nextAllocId := 2, allocations := [a] } }

/-- How `op` ends under Tree Borrows on the one element of `tbVecSliceState`,
taken as an `elem`, with the index or the middle `0`. -/
private noncomputable def tbOneElemCall (op : CoreCallOp) (elem dstTy : MirTy) :
    Option FaultKind :=
  match execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
      tbVecSliceState op
      [(.ref .mut (.slice elem), .slicePtr ⟨some 1, 0, .isize⟩ 1),
       (.int .isize false, .scalar ⟨.isize, false, 0⟩)]
      [.ptrTag (some 1), .none] dstTy with
  | (.fault k, _, _) => some k
  | _ => none

/-- Anti-overreach canary: both calls run on an array of bytes. -/
theorem positive_tb_slice_elem_calls :
    let elem : MirTy := .array (.int .i8 false) 24
    let half : MirTy := .ref .mut (.slice elem)
    tbOneElemCall .sliceGetUncheckedIndex elem (.ref .mut elem) = none ∧
    tbOneElemCall (.sliceSplitAt .mut elem) elem (.tuple [half, half]) = none :=
  ⟨rfl, rfl⟩

/-- Guard `tb_get_unchecked_index_heap_elem`: under Tree Borrows,
`get_unchecked_mut` refuses an element that owns a heap buffer. -/
theorem refute_tb_get_unchecked_index_heap_elem :
    let elem : MirTy := .vec (.int .i8 false)
    tbOneElemCall .sliceGetUncheckedIndex elem (.ref .mut elem) =
      some .unsupported :=
  rfl

/-- Guard `tb_slice_split_at_heap_elem`: so does `split_at_mut`. -/
theorem refute_tb_slice_split_at_heap_elem :
    let elem : MirTy := .vec (.int .i8 false)
    let half : MirTy := .ref .mut (.slice elem)
    tbOneElemCall (.sliceSplitAt .mut elem) elem (.tuple [half, half]) =
      some .unsupported :=
  rfl

/-- Guard `tb_slice_as_mut_ptr_no_writable`: `sliceAsMutPtr` keeps the returned
`*mut u8` tag in `Reserved` (not `Unique`), so a subsequent read through the
parent slice tag (`self.len()`) does not freeze the raw pointer before a write.
-/
theorem refute_tb_slice_as_mut_ptr_no_writable :
    (match execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        tbTwoAllocState (.sliceAsMutPtr (.int .i8 false))
        [(.ref .mut (.slice (.int .i8 false)), .slicePtr ⟨some 1, 0, .isize⟩ 2)]
        [.ptrTag (some 1)] (.rawPtr .mut (.int .i8 false)) with
     | (.ok _ _, ptrTag, st1) =>
       match tbAccessMem st1 (some 1) (some 1) 0 2 .read with
       | .ok st2 =>
         match tbAccessMem st2 (some 1) (tbExtractPtrTag? ptrTag) 0 1 .write with
         | .ok _ => true
         | .error _ => false
       | .error _ => false
     | _ => false) = true :=
  rfl

/-- Guard `tb_slice_from_raw_parts_mut_reborrows_tag`: `sliceFromRawPartsMut`
must reborrow the raw pointer tag into `&mut [T]`, faulting `.undefined` when a
backed non-empty raw pointer lacks a provenance tag. -/
theorem refute_tb_slice_from_raw_parts_mut_reborrows_tag :
    (match execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        tbTwoAllocState (.sliceFromRawPartsMut (.int .i8 false))
        [(.rawPtr .mut (.int .i8 false), .ptr ⟨some 1, 0, .isize⟩),
         (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩)]
        [.ptrTag none, .none] (.ref .mut (.slice (.int .i8 false))) with
     | (.fault .undefined, _, _) => true
     | _ => false) = true :=
  rfl

/-- Guard `tb_ptr_copy_nonoverlapping_checks_tb_access`: `execPtrCopyTb` must
perform Tree Borrows `.read`/`.write` accesses on non-zero copies, faulting
`.undefined` when the destination pointer carries no provenance tag. -/
theorem refute_tb_ptr_copy_nonoverlapping_checks_tb_access :
    (match execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        tbTwoAllocState (.ptrCopyNonoverlapping .shared (.int .i8 false))
        [(.rawPtr .shared (.int .i8 false), .ptr ⟨some 1, 0, .isize⟩),
         (.rawPtr .mut (.int .i8 false), .ptr ⟨some 2, 0, .isize⟩),
         (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩)]
        [.ptrTag (some 1), .ptrTag none, .none] .unit with
     | (.fault .undefined, _, _) => true
     | _ => false) = true :=
  rfl

/-- Guard `tb_cell_call_requires_unfrozen_recv`: `tbBeginTransientCellCall`
fails closed `.error .unsupported` when `recvFacts` leaves `isFreeze = true`
(missing `TbProgramMeta` for `&UnsafeCell<u32>`). -/
theorem refute_tb_cell_call_requires_unfrozen_recv :
    let ucTy : MirTy :=
      .struct_ { id := 9901, size := 4, alignLog2 := 2, fieldOffsets := [0] }
        [.int .i32 false]
    let a : Allocation :=
      { allocId := 1, alignLog2 := 2, mutability := .mut,
        bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none],
        live := true }
    let mem : MemoryState := { allocations := [a], nextAllocId := 2 }
    let tb0 : MiriTbState := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 4
    let st : StateTb :=
      { frames := [], nextFrameId := 2, nextTag := 2, tbState := tb0,
        memTags := [], allocRootTags := [(1, 1)], callerMem := ⟨[a]⟩, mem := mem }
    (match tbBeginTransientCellCall { localFacts := [] } { isFreeze := true }
        st .shared ucTy (.int .i32 false)
        ⟨some 1, 0, .isize⟩ (.ptrTag (some 1)) with
     | .error .unsupported => true
     | _ => false) = true :=
  rfl

/-- Guards `step_v2_core_call_manually_drop_new_transparent`,
`step_v2_core_call_manually_drop_into_inner_transparent`,
`step_v2_core_call_manually_drop_deref_mutability`, and
`step_v2_core_call_manually_drop_deref_ref_valid`:
`manuallyDropNew` and `manuallyDropIntoInner` fail closed with
`.error .unsupported` on non-transparent wrapper layouts, and
`manuallyDropDeref` fails closed on shared/mut mismatches and faults
`.error .undefined` on a null `&ManuallyDrop<u32>` reference. -/
theorem refute_step_v2_manually_drop_guards :
    let u32Ty : MirTy := .int .i32 false
    let mdU32 : MirTy := .struct_ ⟨42, 4, 2, [0]⟩ [u32Ty]
    let paddedU32 : MirTy := .struct_ ⟨43, 8, 2, [0]⟩ [u32Ty]
    let v7 : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 7⟩
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 2, mutability := .mut,
              bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none], live := true } ],
        nextAllocId := 2 }
    execCoreCallOp mem (.manuallyDropNew u32Ty) [(u32Ty, v7)] paddedU32 =
      .error .unsupported ∧
    execCoreCallOp mem (.manuallyDropIntoInner u32Ty)
      [(paddedU32, .tuple [v7])] u32Ty =
      .error .unsupported ∧
    execCoreCallOp mem (.manuallyDropDeref .mut u32Ty)
      [(.ref .shared mdU32, .ptr ⟨some 1, 0, .isize⟩)] (.ref .mut u32Ty) =
      .error .unsupported ∧
    execCoreCallOp mem (.manuallyDropDeref .shared u32Ty)
      [(.ref .shared mdU32, .ptr ⟨none, 0, .isize⟩)] (.ref .shared u32Ty) =
      .error .undefined :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `ref_holders_wrap_fault`: wrapping or unwrapping a `&mut &u32` whose
inner reference dangles is unsupported, because no step has used that one. -/
theorem refute_manually_drop_refs_fault :
    let ty : MirTy := .ref .mut (.ref .shared (.int .i32 false))
    let wrapper : MirTy := .struct_ ⟨44, 8, 3, [0]⟩ [ty]
    let v : Val := .ptr ⟨some 1, 0, .isize⟩
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 3, mutability := .mut,
              bytes := List.replicate 8 (.init 0 (some 9)) } ],
        nextAllocId := 2 }
    execCoreCallOp mem (.manuallyDropNew ty) [(ty, v)] wrapper =
      .error .unsupported ∧
    execCoreCallOp mem (.manuallyDropIntoInner ty)
      [(wrapper, .tuple [v])] ty = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.manuallyDropNew ty) [(ty, v)] wrapper =
      .error .undefined :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `step_v2_core_call_maybe_uninit_shape`,
`step_v2_core_call_maybe_uninit_assume_init_undef`, and
`step_v2_core_call_maybe_uninit_assume_init_ref_valid`: `MaybeUninit<u32>`
operations fail closed with `.error .unsupported` on a union that is not
`[(), ManuallyDrop<u32>]`, `assume_init` faults `.error .undefined` on
uninitialized bytes and on an invalid `bool` byte `2`, and
`assume_init_ref` faults `.error .undefined` on uninitialized memory. -/
theorem refute_step_v2_maybe_uninit_guards :
    let u32Ty : MirTy := .int .i32 false
    let muU32 : MirTy :=
      .union_ ⟨50, 4, 2, [0, 0]⟩ [.unit, .struct_ ⟨51, 4, 2, [0]⟩ [u32Ty]]
    let notMu : MirTy :=
      .union_ ⟨52, 4, 2, [0, 0]⟩
        [.unit, .struct_ ⟨53, 4, 2, [0]⟩ [.int .i32 true]]
    let muBool : MirTy :=
      .union_ ⟨54, 1, 0, [0, 0]⟩ [.unit, .struct_ ⟨55, 1, 0, [0]⟩ [.bool]]
    let v7 : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 7⟩
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 2, mutability := .mut,
              bytes := [.uninit, .uninit, .uninit, .uninit], live := true } ],
        nextAllocId := 2 }
    execCoreCallOp mem (.maybeUninitNew u32Ty) [(u32Ty, v7)] notMu =
      .error .unsupported ∧
    execCoreCallOp mem (.maybeUninitAssumeInit u32Ty)
      [(muU32, .bytes [.uninit, .uninit, .uninit, .uninit])] u32Ty =
      .error .undefined ∧
    execCoreCallOp mem (.maybeUninitAssumeInit .bool)
      [(muBool, .bytes [.init 2 none])] .bool =
      .error .undefined ∧
    execCoreCallOp mem (.maybeUninitAssumeInitRef u32Ty)
      [(.ref .shared muU32, .ptr ⟨some 1, 0, .isize⟩)] (.ref .shared u32Ty) =
      .error .undefined :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `step_v2_core_call_maybe_uninit_zeroed_padding`:
`MaybeUninit::<T>::zeroed()` has no value in the padding of `T`, here
`#[repr(C)] struct { a: u8, b: u16 }`. -/
theorem refute_step_v2_maybe_uninit_zeroed_padding :
    let ty : MirTy :=
      .struct_ ⟨56, 4, 1, [0, 2]⟩ [.int .i8 false, .int .i16 false]
    execCoreCallOp MemoryState.empty (.maybeUninitZeroed ty) []
        (.union_ ⟨57, 4, 1, [0, 0]⟩ [.unit, .struct_ ⟨58, 4, 1, [0]⟩ [ty]]) =
      .ok (.bytes [.init 0 none, .uninit, .init 0 none, .init 0 none]) :=
  rfl

/-- Guard `tb_ptr_arith_preserves_tag`: pure provenance-preserving pointer
arithmetic (`ptrOffset`, `ptrByteAdd`, etc.) preserves the input pointer's
Tree Borrows provenance tag in `execCoreCallTb`. -/
theorem refute_tb_ptr_arith_preserves_tag :
    (match execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        tbTwoAllocState (.ptrByteAdd .mut (.int .i8 false))
        [(.rawPtr .mut (.int .i8 false), .ptr ⟨some 1, 0, .isize⟩),
         (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩)]
        [.ptrTag (some 1), .none] (.rawPtr .mut (.int .i8 false)) with
     | (.ok (.ptr p) _, .ptrTag (some 1), _) => Nat.beq p.offsetBytes.toNat 1
     | _ => false) = true ∧
    (match execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        tbTwoAllocState (.ptrOffset .mut (.int .i8 false))
        [(.rawPtr .mut (.int .i8 false), .ptr ⟨some 1, 0, .isize⟩),
         (.int .isize true, .scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)]
        [.ptrTag (some 1), .none] (.rawPtr .mut (.int .i8 false)) with
     | (.ok (.ptr p) _, .ptrTag (some 1), _) => Nat.beq p.offsetBytes.toNat 1
     | _ => false) = true :=
  ⟨rfl, rfl⟩

/-- Guards `step_v2_core_call_simd_splat_arg_ty`,
`step_v2_core_call_simd_from_array_len`, and
`step_v2_core_call_simd_to_array_dst`: each portable SIMD `CoreCallOp` fails
closed with `.error .unsupported` on lane type, array length, or destination
type mismatches. -/
theorem refute_step_v2_simd_core_call_guards :
    let u32Ty : MirTy := .int .i32 false
    let i32Ty : MirTy := .int .i32 true
    let simdTy : MirTy := .simd (.int .i32 false) 4 4
    let v7 : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 7⟩
    let v4 : Val := .array [v7, v7, v7, v7]
    execCoreCallOp MemoryState.empty (.simdSplat simdTy)
      [(i32Ty, v7)] simdTy = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.simdFromArray simdTy)
      [(.array u32Ty 3, v4)] simdTy = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.simdToArray simdTy)
      [(simdTy, v4)] (.array u32Ty 3) = .error .unsupported :=
  ⟨rfl, rfl, rfl⟩

/-- Check the slot at its Tree Borrows type, reject a dangling slot,
and keep the reference and destination types in agreement, including
when the argument is None. -/
theorem refute_step_v2_tb_option_unwrap_validates_payload :
    let slot : Allocation :=
      { allocId := 1, alignLog2 := 3, mutability := .mut
        bytes := List.replicate 8 (.init 0 (some 2)), live := true }
    let st := { tbTwoAllocState with
      mem := { allocations := [slot, tbSliceAlloc2], nextAllocId := 3 }
      tbState := miriInitAllocTree
        (miriInitAllocTree { frames := [], allocTrees := [] } 1 1 8) 2 2 2 }
    let word := MirTy.int .isize false
    let byte := MirTy.int .i8 false
    let inner := MirTy.ref .mut (.ref .shared byte)
    let run (i src dst : MirTy) (v : Option Val) :=
      execCoreCallTb { implicitWrites := true } 0 { isFreeze := true } st
        (.optionUnwrap i) [(.option src, .optionVal v)] [.some (.ptrTag (some 1))] dst
    isSupportedTbLocalTy (.option inner) = true ∧
    isSupportedV2LocalTy (.option inner) = false ∧
    layoutOfTyV2 (.option inner) = none ∧
    (match run inner inner inner (some (.ptr ⟨some 1, 0, .isize⟩)) with
     | (.ok (.ptr _) _, .ptrTag (some 4), st') => st'.tbState.frames.isEmpty
     | _ => false) = true ∧
    (run inner inner inner (some (.ptr ⟨none, 8, .isize⟩))).1 =
      .fault .undefined ∧
    (run inner inner byte none).1 = .fault .unsupported ∧
    (run inner byte inner none).1 = .fault .unsupported ∧
    (run inner inner inner none).1 = .panicked ∧
    (run word word word (some (.bool true))).1 = .fault .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The protected mutable argument writes before the return reborrow.
Only an explicit read-only call can preserve the competing shared tag.
The same rule applies to either option representation. -/
theorem refute_page_option_unwrap_entry :
    let byte := MirTy.int .i8 false
    let inner := MirTy.ref .mut byte
    let p := Val.ptr ⟨some 1, 0, .isize⟩
    let tag := TbTagVal.ptrTag (some 1)
    let adt := MirTy.adtEnum
      ⟨15, 8, 3, .isize, true, [0, 1], 0, .isize, false, 0,
        18446744073709551615, .niche 1 0 0 0⟩
      [.struct_ ⟨16, 8, 3, []⟩ [], .struct_ ⟨17, 8, 3, [0]⟩ [inner]]
    let live := fun (writes encoded : Bool) =>
      match tbReborrowVal tbTwoAllocState none .default_ false (.ref .shared byte)
          p tag { isFreeze := true } none with
      | .error _ => none
      | .ok (st, loan) =>
        let arg := if encoded then (adt, Val.adtVal 1 (.tuple [p]))
          else (.option inner, Val.optionVal (some p))
        let t := if encoded then TbTagVal.some (.seq [tag]) else .some tag
        match execCoreCallTb { implicitWrites := writes } 0 { isFreeze := true }
            st (.optionUnwrap inner) [arg] [t] inner with
        | (.ok _ _, .ptrTag (some 5), st') =>
          match tbAccessMem st' (some 1) (tbExtractPtrTag? loan) 0 1 .read with
          | .ok _ => some true
          | .error .undefined => some false
          | _ => none
        | _ => none
    live true false = some false ∧ live false false = some true ∧
    live true true = some false ∧ live false true = some true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A shared struct reference is a Tree Borrows payload even when the
referent contains another reference. Validate its active field too. -/
theorem refute_page_option_unwrap_borrowed_struct :
    let entry := MirTy.struct_ ⟨18, 8, 3, [0]⟩ [.ref .shared (.int .i8 false)]
    let inner := MirTy.ref .shared entry
    let adt := MirTy.adtEnum
      ⟨15, 8, 3, .isize, true, [0, 1], 0, .isize, false, 0,
        18446744073709551615, .niche 1 0 0 0⟩
      [.struct_ ⟨16, 8, 3, []⟩ [], .struct_ ⟨17, 8, 3, [0]⟩ [inner]]
    let run := fun id v =>
      let slot : Allocation := ⟨1, 3, .mut, List.replicate 8 (.init 0 (some id)), true⟩
      let st := { tbTwoAllocState with
        mem := { allocations := [slot, tbSliceAlloc2], nextAllocId := 3 }
        memTags := [⟨1, 0, 2⟩]
        tbState := miriInitAllocTree
          (miriInitAllocTree { frames := [], allocTrees := [] } 1 1 8) 2 2 2 }
      (execCoreCallTb { implicitWrites := true } 0 { isFreeze := true } st
        (.optionUnwrap inner) [(adt, v)] [.some (.seq [.ptrTag (some 1)])] inner).1
    let x := Val.adtVal 1 (.tuple [.ptr ⟨some 1, 0, .isize⟩])
    isSupportedTbLocalTy inner = true ∧ tyNeedsRefHolderV2 inner = true ∧
    (match run 2 x with | .ok (.ptr _) _ => true | _ => false) = true ∧
    run 3 x = .fault .undefined ∧ run 2 (.adtVal 0 (.tuple [])) = .panicked :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A direct Option has one layer of tags. Preserve a raw pointer's tag,
reject a missing wrapper, reborrow a shared reference and panic on None. -/
theorem refute_step_v2_tb_option_unwrap_reborrows_payload :
    let ptr : Val := .ptr ⟨some 1, 0, .isize⟩
    let raw : MirTy := .rawPtr .mut (.int .i8 false)
    let refTy : MirTy := .ref .shared (.int .i8 false)
    let run (ty : MirTy) (v : Option Val) (tag : TbTagVal) :=
      execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        tbTwoAllocState (.optionUnwrap ty) [(.option ty, .optionVal v)] [tag] ty
    (match run raw (some ptr) (.some (.ptrTag (some 1))) with
     | (.ok (.ptr _) _, .ptrTag (some 1), _) => true
     | _ => false) = true ∧
    (match run raw (some ptr) .none with
     | (.fault .unsupported, _, _) => true
     | _ => false) = true ∧
    (match run refTy (some ptr) (.some (.ptrTag none)) with
     | (.fault .undefined, _, _) => true
     | _ => false) = true ∧
    (match run refTy none .none with
     | (.panicked, _, _) => true
     | _ => false) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `step_v2_tb_adt_option_is_some_reborrows_tag`,
`step_v2_tb_adt_option_take_writes_tb_access`,
`step_v2_tb_adt_option_take_no_ref`,
`step_v2_tb_adt_option_unwrap_preserves_tag`,
`step_v2_tb_adt_option_unwrap_malformed_tag_unsupported`, and
`step_v2_tb_adt_option_unwrap_reborrows_ref`: Profile v3 Tree Borrows
`execCoreCallTb` reborrows `&Option<T>` on `is_some`/`is_none`, enforces TB
write access and ref-free gating on `Option::take`, and preserves/validates
provenance tags and reborrows references on `Option::unwrap` for payload-enum
`Option<T>`. -/
theorem refute_step_v2_tb_adt_option_guards :
    let u8Ty : MirTy := .int .i8 false
    let nzTy : MirTy := .nonZero .i32 false
    let optNzTy : MirTy :=
      .adtEnum ⟨950, 4, 2, .isize, true, [0, 1], 0, .i32, false, 0, 4294967295,
        .niche 1 0 0 0⟩
        [.struct_ ⟨951, 4, 2, []⟩ [], .struct_ ⟨952, 4, 2, [0]⟩ [nzTy]]
    let boxWrapTy : MirTy := .struct_ ⟨953, 8, 3, [0]⟩ [.box u8Ty]
    let optBoxWrapTy : MirTy :=
      .adtEnum ⟨954, 16, 3, .isize, true, [0, 1], 0, .i64, false, 0, 1, .direct⟩
        [.struct_ ⟨955, 16, 3, []⟩ [], .struct_ ⟨956, 16, 3, [8]⟩ [boxWrapTy]]
    let rawMutU8 : MirTy := .rawPtr .mut u8Ty
    let optRawTy : MirTy :=
      .adtEnum ⟨957, 8, 3, .isize, true, [0, 1], 0, .i64, false, 0, 1, .direct⟩
        [.struct_ ⟨958, 8, 3, []⟩ [], .struct_ ⟨959, 8, 3, [0]⟩ [rawMutU8]]
    let refU8 : MirTy := .ref .shared u8Ty
    let optRefTy : MirTy :=
      .adtEnum ⟨960, 8, 3, .isize, true, [0, 1], 0, .i64, false, 0, 1, .direct⟩
        [.struct_ ⟨961, 8, 3, []⟩ [], .struct_ ⟨962, 8, 3, [0]⟩ [refU8]]
    let nzAlloc : Allocation :=
      { allocId := 1, alignLog2 := 2, mutability := .mut,
        bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none],
        live := true }
    let nzMem : MemoryState := { nextAllocId := 2, allocations := [nzAlloc] }
    let tbInit := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 4
    let stNz : StateTb :=
      { frames := [], nextFrameId := 2, nextTag := 2, tbState := tbInit,
        memTags := [], allocRootTags := [(1, 1)], callerMem := ⟨[nzAlloc]⟩,
        mem := nzMem }
    let stNzFrozen : StateTb :=
      match miriReborrowTagRanged nzMem tbInit Option.none 1 2 1 .shared false
          .default_ false { isFreeze := true } 0 4 with
      | .ok (tb2, _) => { stNz with nextTag := 3, tbState := tb2 }
      | .err _ _ => stNz
    let boxAllocBytes : List AllocByte :=
      match encodeValV2 profileV2TargetEndian optBoxWrapTy (.adtVal 0 (.tuple [])) with
      | .ok bs => bs
      | .error _ => List.replicate 16 (.init 0 none)
    let boxAlloc : Allocation :=
      { allocId := 1, alignLog2 := 3, mutability := .mut,
        bytes := boxAllocBytes, live := true }
    let boxMem : MemoryState := { nextAllocId := 2, allocations := [boxAlloc] }
    let tbBox := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 16
    let stBox : StateTb :=
      { frames := [], nextFrameId := 2, nextTag := 2, tbState := tbBox,
        memTags := [], allocRootTags := [(1, 1)], callerMem := ⟨[boxAlloc]⟩,
        mem := boxMem }
    (match execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        stNz (.optionIsSome nzTy)
        [(.ref .shared optNzTy, .ptr ⟨some 1, 0, .isize⟩)]
        [.ptrTag (some 1)] .bool with
     | (.ok (.bool true) _, .none, _) => true
     | _ => false) = true ∧
    (match execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        stNz (.optionIsSome nzTy)
        [(.ref .shared optNzTy, .ptr ⟨some 1, 0, .isize⟩)]
        [.ptrTag none] .bool with
     | (.fault .undefined, _, _) => true
     | _ => false) = true ∧
    (match execCoreCallTb { implicitWrites := false } 0 { isFreeze := true }
        stNzFrozen (.optionTake nzTy)
        [(.ref .mut optNzTy, .ptr ⟨some 1, 0, .isize⟩)]
        [.ptrTag (some 2)] optNzTy with
     | (.fault .undefined, _, _) => true
     | _ => false) = true ∧
    (match execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        stBox (.optionTake boxWrapTy)
        [(.ref .mut optBoxWrapTy, .ptr ⟨some 1, 0, .isize⟩)]
        [.ptrTag (some 1)] optBoxWrapTy with
     | (.fault .unsupported, _, _) => true
     | _ => false) = true ∧
    (match execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        tbTwoAllocState (.optionUnwrap rawMutU8)
        [(optRawTy, .adtVal 1 (.tuple [.ptr ⟨some 1, 0, .isize⟩]))]
        [.some (.seq [.ptrTag (some 1)])] rawMutU8 with
     | (.ok (.ptr _) _, .ptrTag (some 1), _) => true
     | _ => false) = true ∧
    (match execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        tbTwoAllocState (.optionUnwrap rawMutU8)
        [(optRawTy, .adtVal 1 (.tuple [.ptr ⟨some 1, 0, .isize⟩]))]
        [.none] rawMutU8 with
     | (.fault .unsupported, _, _) => true
     | _ => false) = true ∧
    (match execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
        tbTwoAllocState (.optionUnwrap refU8)
        [(optRefTy, .adtVal 1 (.tuple [.ptr ⟨some 1, 0, .isize⟩]))]
        [.some (.seq [.ptrTag none])] refU8 with
     | (.fault .undefined, _, _) => true
     | _ => false) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `step_v2_core_call_simd_lanewise_operand_ty`,
`step_v2_core_call_simd_cmp_mask_width`, and
`step_v2_core_call_simd_shl_unchecked`: a lane-wise SIMD intrinsic fails
closed on a non-vector operand type or a comparison mask of another lane
width, and `simd_shl` by the lane width is undefined behavior. -/
theorem refute_step_v2_simd_lanewise_guards :
    let u32Ty : MirTy := .int .i32 false
    let simdTy : MirTy := .simd (.int .i32 false) 4 4
    let v7 : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 7⟩
    let v32 : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 32⟩
    let v4 : Val := .array [v7, v7, v7, v7]
    execCoreCallOp MemoryState.empty (.simdAdd simdTy)
      [(.array u32Ty 4, v4), (simdTy, v4)] simdTy = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.simdEq simdTy)
      [(simdTy, v4), (simdTy, v4)] (.simd (.int .i16 true) 4 3) =
      .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.simdShl simdTy)
      [(simdTy, v4), (simdTy, .array [v7, v7, v7, v32])] simdTy =
      .error .undefined :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `step_v2_core_call_simd_{add, sub, mul, div, rem, shr, and, or,
xor, eq, ne, lt, le, gt, ge}_binop`: each lane-wise SIMD intrinsic applies
its own `BinOp` per lane, comparisons return `!0` / `0` masks, and
`simd_shr` by the lane width is undefined behavior. -/
theorem refute_step_v2_simd_lanewise_binop_map :
    let uTy : MirTy := .simd (.int .i32 false) 4 4
    let mTy : MirTy := .simd (.int .i32 true) 4 4
    let u (n : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩
    let i (n : Nat) : Val := .scalar ⟨.i32, true, BitVec.ofNat 128 n⟩
    let t : Val := i 0xFFFFFFFF
    let f : Val := i 0
    let l : Val := .array [u 7, u 1, u 6, u 3]
    let r : Val := .array [u 2, u 1, u 3, u 5]
    let run (op : CoreCallOp) (dst : MirTy) : Except FaultKind Val :=
      execCoreCallOp MemoryState.empty op [(uTy, l), (uTy, r)] dst
    run (.simdAdd uTy) uTy = .ok (.array [u 9, u 2, u 9, u 8]) ∧
    run (.simdSub uTy) uTy = .ok (.array [u 5, u 0, u 3, u 0xFFFFFFFE]) ∧
    run (.simdMul uTy) uTy = .ok (.array [u 14, u 1, u 18, u 15]) ∧
    run (.simdDiv uTy) uTy = .ok (.array [u 3, u 1, u 2, u 0]) ∧
    run (.simdRem uTy) uTy = .ok (.array [u 1, u 0, u 0, u 3]) ∧
    run (.simdAnd uTy) uTy = .ok (.array [u 2, u 1, u 2, u 1]) ∧
    run (.simdOr uTy) uTy = .ok (.array [u 7, u 1, u 7, u 7]) ∧
    run (.simdXor uTy) uTy = .ok (.array [u 5, u 0, u 5, u 6]) ∧
    run (.simdEq uTy) mTy = .ok (.array [f, t, f, f]) ∧
    run (.simdNe uTy) mTy = .ok (.array [t, f, t, t]) ∧
    run (.simdLt uTy) mTy = .ok (.array [f, f, f, t]) ∧
    run (.simdLe uTy) mTy = .ok (.array [f, t, f, t]) ∧
    run (.simdGt uTy) mTy = .ok (.array [t, f, t, f]) ∧
    run (.simdGe uTy) mTy = .ok (.array [t, t, t, f]) ∧
    execCoreCallOp MemoryState.empty (.simdShr uTy)
      [(uTy, l), (uTy, .array [u 0, u 0, u 0, u 32])] uTy = .error .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `step_v2_core_call_int_from_{pair_admitted, pair_table_default,
arg_width, scalar_width, arg_signed, scalar_signed, dst_ty, cast}`: `.intFrom`
refuses a pair that `core` has no lossless `From` impl for, an argument whose
declared type or scalar disagrees with the op's source type, and a destination
other than the op's target type, all as `.unsupported`; an admitted call
zero-extends an unsigned source and sign-extends a signed one. -/
theorem refute_step_v2_int_from_guards :
    let u8Ty : MirTy := .int .i8 false
    let u16Ty : MirTy := .int .i16 false
    let sc (w : IntWidth) (s : Bool) (n : Nat) : Val :=
      .scalar ⟨w, s, BitVec.ofNat 128 n⟩
    let widen (arg : MirTy × Val) (dst : MirTy) : Except FaultKind Val :=
      execCoreCallOp MemoryState.empty (.intFrom .i8 false .i16 false) [arg] dst
    execCoreCallOp MemoryState.empty (.intFrom .i32 false .i32 true)
      [(.int .i32 false, sc .i32 false 0xFFFFFFFF)] (.int .i32 true) =
      .error .unsupported ∧
    widen (u16Ty, sc .i8 false 1) u16Ty = .error .unsupported ∧
    widen (u8Ty, sc .i16 false 0x1FF) u16Ty = .error .unsupported ∧
    widen (.int .i8 true, sc .i8 false 1) u16Ty = .error .unsupported ∧
    widen (u8Ty, sc .i8 true 0xFF) u16Ty = .error .unsupported ∧
    widen (u8Ty, sc .i8 false 1) (.int .i32 false) = .error .unsupported ∧
    widen (u8Ty, sc .i8 false 0xFF) u16Ty = .ok (sc .i16 false 0xFF) ∧
    execCoreCallOp MemoryState.empty (.intFrom .i8 true .i64 true)
      [(.int .i8 true, sc .i8 true 0xFF)] (.int .i64 true) =
      .ok (sc .i64 true 0xFFFFFFFFFFFFFFFF) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `step_v2_core_call_int_try_from_{pair_admitted,
pair_excludes_identity, pair_excludes_lossless, arg_width, arg_signed,
scalar_width, scalar_signed, scalar_wf, ok_width, ok_signed, err_enum_admitted,
err_enum_discriminants, below_min, signed_min, unsigned_min,
neg_overflow_kind, above_max, signed_max, unsigned_max, pos_overflow_kind,
cast, ok_variant}`: `.intTryFrom` refuses a pair that `core` has no checked
`TryFrom` impl for, an argument whose declared type or scalar disagrees with
the op's source type, and a destination that is not a `Result` of the op's
target type and an error struct around the six-variant error kind enum, all
as `.unsupported`. An admitted call returns `Err` with kind `NegOverflow`
(variant 3) below the target minimum, `Err` with kind `PosOverflow`
(variant 2) above the target maximum, and otherwise `Ok` of the value cast to
the target type. -/
theorem refute_step_v2_int_try_from_guards :
    let u8Ty : MirTy := .int .i8 false
    let u16Ty : MirTy := .int .i16 false
    let i8Ty : MirTy := .int .i8 true
    let i16Ty : MirTy := .int .i16 true
    let kind : EnumTy :=
      { id := 1, discrWidth := .isize, discrSigned := true
      , tagRepr := .scalar .i8 false, discriminants := [0, 1, 2, 3, 4, 5] }
    let resOf (okTy : MirTy) (ety : EnumTy) : MirTy :=
      .adtEnum
        { id := 2, size := 2, alignLog2 := 0, discrWidth := .isize
        , discrSigned := true, discriminants := [0, 1], tagOffset := 0
        , tagWidth := .i8, tagSigned := false, tagValidStart := 0
        , tagValidEnd := 1, encoding := .direct }
        [.struct_ ⟨3, 2, 0, [1]⟩ [okTy],
          .struct_ ⟨4, 2, 0, [1]⟩ [.struct_ ⟨5, 1, 0, [0]⟩ [.enum ety]]]
    let res (w : IntWidth) (s : Bool) : MirTy := resOf (.int w s) kind
    let sc (w : IntWidth) (s : Bool) (n : Nat) : Val :=
      .scalar ⟨w, s, BitVec.ofNat 128 n⟩
    let ok (v : Val) : Val := .adtVal 0 (.tuple [v])
    let err (k : Nat) : Val :=
      .adtVal 1 (.tuple [.tuple [.enumVal kind k]])
    let narrow (arg : MirTy × Val) (dst : MirTy) : Except FaultKind Val :=
      execCoreCallOp MemoryState.empty (.intTryFrom .i16 false .i8 false)
        [arg] dst
    execCoreCallOp MemoryState.empty (.intTryFrom .i8 false .i16 false)
      [(u8Ty, sc .i8 false 1)] (res .i16 false) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.intTryFrom .i16 false .i16 false)
      [(u16Ty, sc .i16 false 1)] (res .i16 false) = .error .unsupported ∧
    narrow (u8Ty, sc .i16 false 1) (res .i8 false) = .error .unsupported ∧
    narrow (i16Ty, sc .i16 false 1) (res .i8 false) = .error .unsupported ∧
    narrow (u16Ty, sc .i8 false 1) (res .i8 false) = .error .unsupported ∧
    narrow (u16Ty, sc .i16 true 1) (res .i8 false) = .error .unsupported ∧
    narrow (u16Ty, sc .i16 false 0x10000) (res .i8 false) =
      .error .unsupported ∧
    narrow (u16Ty, sc .i16 false 1) (res .i16 false) = .error .unsupported ∧
    narrow (u16Ty, sc .i16 false 1) (res .i8 true) = .error .unsupported ∧
    narrow (u16Ty, sc .i16 false 1)
      (resOf u8Ty { kind with tagRepr := .zeroSized }) = .error .unsupported ∧
    narrow (u16Ty, sc .i16 false 1)
      (resOf u8Ty { kind with discriminants := [0, 1, 2, 3, 4] }) =
      .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.intTryFrom .i8 true .i8 false)
      [(i8Ty, sc .i8 true 0xFF)] (res .i8 false) = .ok (err 3) ∧
    narrow (u16Ty, sc .i16 false 0x100) (res .i8 false) = .ok (err 2) ∧
    narrow (u16Ty, sc .i16 false 200) (res .i8 false) =
      .ok (ok (sc .i8 false 200)) ∧
    execCoreCallOp MemoryState.empty (.intTryFrom .i16 true .i8 true)
      [(i16Ty, sc .i16 true 0xFFFF)] (res .i8 true) =
      .ok (ok (sc .i8 true 0xFF)) ∧
    execCoreCallOp MemoryState.empty (.intTryFrom .i8 false .i8 true)
      [(u8Ty, sc .i8 false 0x80)] (res .i8 true) = .ok (err 2) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

/-- Require a boolean destination for CPU detection. -/
theorem refute_step_v2_x86_detect :
    execCoreCallOp MemoryState.empty (.x86Detect .avx2 true) [] .unit =
      .error .unsupported :=
  rfl


/-- Check the broadcast result type. -/
theorem refute_step_v2_x86_set1_epi32 :
    execCoreCallOp MemoryState.empty (.x86Set1Epi32 .unit)
      [(.int .i32 true, .scalar ⟨.i32, true, 0⟩)]
      (.simd (.int .i64 true) 4 5) = .error .unsupported :=
  rfl


/-- Check the number of constructor arguments. -/
theorem refute_step_v2_x86_set_epi64 :
    let ty := MirTy.simd (.int .i64 true) 4 5
    execCoreCallOp MemoryState.empty (.x86SetEpi64 ty) [] ty =
      .error .unsupported :=
  rfl


/-- Require both inputs to match the product type. -/
theorem refute_step_v2_x86_mul_epu32 :
    let ty := MirTy.simd (.int .i64 true) 4 5
    let v := Val.array (List.replicate 4 (.scalar ⟨.i64, true, 0⟩))
    execCoreCallOp MemoryState.empty (.x86MulEpu32 ty)
      [(ty, v), (.array (.int .i64 true) 4, v)] ty = .error .unsupported :=
  rfl


/-- Require eight-bit shift and shuffle immediates. -/
theorem refute_step_v2_x86_immediate :
    let ty := MirTy.simd (.int .i64 true) 4 5
    let v := Val.array (List.replicate 4 (.scalar ⟨.i64, true, 0⟩))
    execCoreCallOp MemoryState.empty (.x86SrliEpi64 ty 256)
      [(ty, v)] ty = .error .unsupported :=
  rfl

/-- Guard `step_v2_x86_layout`: only the right shift has a version for
`__m128i`. -/
theorem refute_step_v2_x86_layout :
    let ty := MirTy.simd (.int .i64 true) 2 4
    let v := Val.array (List.replicate 2 (.scalar ⟨.i64, true, 0⟩))
    execCoreCallOp MemoryState.empty (.x86SlliEpi64 ty 1)
      [(ty, v)] ty = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.x86MulEpu32 ty)
      [(ty, v), (ty, v)] ty = .error .unsupported :=
  ⟨rfl, rfl⟩

noncomputable def neonU64x2Ty : MirTy := .simd (.int .i64 false) 2 4
noncomputable def neonU32x2Ty : MirTy := .simd (.int .i32 false) 2 3

/-- A vector value of two unsigned lanes. -/
noncomputable def neonPair (w : IntWidth) (x y : BitVec 128) : Val :=
  .array [.scalar ⟨w, false, x⟩, .scalar ⟨w, false, y⟩]

/-- Guards `step_v2_neon_result_type` and `step_v2_neon_valid_lanes`: a NEON
operation has one result type, and its lanes are integers of the lane type. -/
theorem refute_step_v2_neon_typed :
    let run := fun v dst =>
      execCoreCallOp MemoryState.empty .neonMovnU64 [(neonU64x2Ty, v)] dst
    run (neonPair .i64 1 2) neonU64x2Ty = .error .unsupported ∧
      run (neonPair .i32 1 2) neonU32x2Ty = .error .unsupported ∧
      run (neonPair .i64 0x100000001 2) neonU32x2Ty =
        .ok (neonPair .i32 1 2) :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `step_v2_neon_shrn_min`, `step_v2_neon_shrn_max`,
`step_v2_neon_shr_min`, `step_v2_neon_shr_max`, `step_v2_neon_shl_max`, and
`step_v2_neon_ext_max`: the immediates are those that the static assertions of
the intrinsics accept. -/
theorem refute_step_v2_neon_immediate :
    let v := neonPair .i64 0x8000000000000001 2
    let run := fun op dst =>
      execCoreCallOp MemoryState.empty op [(neonU64x2Ty, v)] dst
    let ext := fun imm =>
      execCoreCallOp MemoryState.empty (.neonExtU64 imm)
        [(neonU64x2Ty, v), (neonU64x2Ty, neonPair .i64 3 4)] neonU64x2Ty
    run (.neonShrnU64 0) neonU32x2Ty = .error .unsupported ∧
      run (.neonShrnU64 33) neonU32x2Ty = .error .unsupported ∧
      run (.neonShrU64 0) neonU64x2Ty = .error .unsupported ∧
      run (.neonShrU64 65) neonU64x2Ty = .error .unsupported ∧
      run (.neonShlU64 64) neonU64x2Ty = .error .unsupported ∧
      ext 2 = .error .unsupported ∧
      run (.neonShrnU64 32) neonU32x2Ty = .ok (neonPair .i32 0x80000000 0) ∧
      run (.neonShrU64 64) neonU64x2Ty = .ok (neonPair .i64 0 0) ∧
      run (.neonShlU64 63) neonU64x2Ty =
        .ok (neonPair .i64 0x8000000000000000 0) ∧
      ext 1 = .ok (neonPair .i64 2 3) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `step_v2_neon_ext_big_endian`: `vextq_u64` extracts other lanes on a
big-endian target, where it reverses its arguments and its result. -/
theorem refute_step_v2_neon_ext_byte_order :
    let ext := fun order imm =>
      @execCoreCallOp order lp64Layout MemoryState.empty (.neonExtU64 imm)
        [(neonU64x2Ty, neonPair .i64 1 2), (neonU64x2Ty, neonPair .i64 3 4)]
        neonU64x2Ty
    ext ⟨.little⟩ 1 = .ok (neonPair .i64 2 3) ∧
      ext ⟨.big⟩ 1 = .ok (neonPair .i64 4 1) ∧
      ext ⟨.big⟩ 0 = .ok (neonPair .i64 1 2) :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `step_v2_neon_operand_types`: a NEON operation refuses vectors with
other lanes. -/
theorem refute_step_v2_neon_operand_types :
    execCoreCallOp MemoryState.empty .neonMullU32
      [(neonU64x2Ty, neonPair .i64 1 2), (neonU64x2Ty, neonPair .i64 3 4)]
      neonU64x2Ty = .error .unsupported :=
  rfl

/-- Guards `step_v2_neon_ptr_mutability` and `step_v2_neon_ptr_element`: the
memory intrinsics take a pointer of one mutability to one element type. -/
theorem refute_step_v2_neon_ptr_cast :
    let p : Val := .ptr ⟨some 1, 0, .isize⟩
    let u64Ty : MirTy := .int .i64 false
    neonPtrCastV2 .shared neonU64x2Ty [(.rawPtr .mut u64Ty, p)] = none ∧
      neonPtrCastV2 .shared neonU64x2Ty
        [(.rawPtr .shared (.int .i8 false), p)] = none ∧
      neonPtrCastV2 .shared neonU64x2Ty [(.rawPtr .shared u64Ty, p)] =
        some [(.rawPtr .shared neonU64x2Ty, p)] :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `step_v2_neon_detect`: the detector has no modeled answer. -/
theorem refute_step_v2_neon_detect :
    execCoreCallWithMemOutcome MemoryState.empty .neonDetect [] .bool =
      .fault .unsupported :=
  rfl

/-- Guard `step_v2_neon_ld1_array_body`: a NEON load reads marked bytes in a
body of the form that `neonArrayAccessV2` checks, but in no other body. -/
theorem refute_step_v2_neon_ld1_array_body :
    let u64Ty : MirTy := .int .i64 false
    let arrRef : MirTy := .ref .shared (.array u64Ty 2)
    let sliceRef : MirTy := .ref .shared (.slice u64Ty)
    let body : Body :=
      { argumentCount := 1, identity := "load"
        locals := [neonU64x2Ty, arrRef, .rawPtr .shared u64Ty, sliceRef, arrRef]
        basicBlocks := [
          { statements := [
              .assign ⟨4, []⟩ (.ref .shared ⟨1, [.deref]⟩),
              .assign ⟨3, []⟩ (.cast .unsize (.move ⟨4, []⟩) sliceRef)]
            terminator := .coreCall (.sliceAsPtr u64Ty) [.move ⟨3, []⟩]
              ⟨2, []⟩ (some 1) .continue_ },
          { statements := []
            terminator := .coreCall (.neonLd1 neonU64x2Ty) [.move ⟨2, []⟩]
              ⟨0, []⟩ (some 2) .continue_ },
          { statements := [], terminator := .return_ }] }
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 3, mutability := .mut,
              bytes := List.replicate 16 (.init 1 (some 1)), live := true } ],
        nextAllocId := 2 }
    let run := fun body =>
      execCoreCallOpInBodyOutcome body mem (.neonLd1 neonU64x2Ty)
        [(.rawPtr .shared u64Ty, .ptr ⟨some 1, 0, .isize⟩)] neonU64x2Ty
    let lane : BitVec 128 := 0x0101010101010101
    run { body with basicBlocks := [] } = .fault .unsupported ∧
      run body = .ok (neonPair .i64 lane lane) mem :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_x86_tb_memory`: the masked x86 loads and stores are not pure
operations. Only `execRawAccessTb` may execute them. -/
theorem refute_step_v2_x86_tb_memory :
    isPureValueCoreCallOpTb (.x86 .mm512MaskzLoaduEpi8) = false ∧
      isPureValueCoreCallOpTb (.x86 .mm512MaskStoreuEpi8) = false :=
  ⟨rfl, rfl⟩

private def rawByteTy : MirTy := .int .i8 false
private def rawHalfTy : MirTy := .int .i16 false

/-- Pointer to the first byte of allocation 1 of `tbTwoAllocState`. -/
private noncomputable def rawPtr1 : Val := .ptr ⟨some 1, 0, .isize⟩

private noncomputable def rawCall (st : StateTb) (op : CoreCallOp)
    (args : List (MirTy × Val)) (tags : List TbTagVal) (dst : MirTy) :
    CoreCallOutcome × TbTagVal × StateTb :=
  execCoreCallTb { implicitWrites := true } 0 { isFreeze := true } st op args
    tags dst

private noncomputable def rawStore (st : StateTb) (tag : TbTagVal) :
    CoreCallOutcome × TbTagVal × StateTb :=
  rawCall st (.ptrWriteUnaligned rawHalfTy)
    [(.rawPtr .mut rawHalfTy, rawPtr1),
      (rawHalfTy, .scalar ⟨.i16, false, BitVec.ofNat 128 0x0201⟩)]
    [tag, .none] .unit

/-- Store the bytes of a vector that `mask` selects at the start of allocation
1. -/
private noncomputable def rawMaskedStore (st : StateTb) (tag : TbTagVal)
    (mask : Nat) : CoreCallOutcome × TbTagVal × StateTb :=
  let lane : Val := .scalar ⟨.i64, true, BitVec.ofNat 128 0x0201⟩
  rawCall st (.x86 .mm512MaskStoreuEpi8)
    [(.rawPtr .mut (.int .i8 true), rawPtr1),
      (.int .i64 false, .scalar ⟨.i64, false, BitVec.ofNat 128 mask⟩),
      (.simd (.int .i64 true) 8 6, .array (List.replicate 8 lane))]
    [tag, .none, .none] .unit

private noncomputable def rawOutcome :
    CoreCallOutcome × TbTagVal × StateTb → Option FaultKind
  | (.fault k, _, _) => some k
  | _ => none

/-- The state and pointer tag after `as_ptr` (`sliceAsPtr`) or `as_mut_ptr`
(`sliceAsMutPtr`) on a slice of allocation 1. -/
private noncomputable def rawDerived (m : Mutability) : StateTb × TbTagVal :=
  let op : CoreCallOp := match m with
    | .shared => .sliceAsPtr rawByteTy
    | .mut => .sliceAsMutPtr rawByteTy
  match rawCall tbTwoAllocState op
      [(.ref m (.slice rawByteTy), .slicePtr ⟨some 1, 0, .isize⟩ 2)]
      [.ptrTag (some 1)] (.rawPtr m rawByteTy) with
  | (.ok _ _, tag, st) => (st, tag)
  | _ => (tbTwoAllocState, .none)

/-- Guards `tb_raw_access_checked` and `tb_raw_store_is_write`: Tree Borrows
decides whether a pointer may be used. A pointer without a tag may not, and one
from `as_ptr` may not be written through. -/
theorem refute_tb_raw_store_through_shared :
    rawOutcome (rawStore tbTwoAllocState (.ptrTag none)) = some .undefined ∧
      rawOutcome (rawStore (rawDerived .shared).1 (rawDerived .shared).2) =
        some .undefined ∧
      rawOutcome (rawStore (rawDerived .mut).1 (rawDerived .mut).2) = none :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `tb_raw_masked_store_is_write`: as above, for a masked store, which
accesses nothing if the mask is 0. -/
theorem refute_tb_raw_masked_store_through_shared :
    let store := rawMaskedStore (rawDerived .shared).1 (rawDerived .shared).2
    rawOutcome (store 3) = some .undefined ∧ rawOutcome (store 0) = none ∧
      rawOutcome (rawMaskedStore (rawDerived .mut).1 (rawDerived .mut).2 3) =
        none :=
  ⟨rfl, rfl, rfl⟩

/-- A pointer from `as_mut_ptr` that a later write through the slice, to the
second byte, has disabled for that byte. -/
private noncomputable def rawStale : StateTb :=
  match tbAccessMem (rawDerived .mut).1 (some 1) (some 1) 1 1 .write with
  | .ok st => st
  | .error _ => tbTwoAllocState

/-- Guards `tb_raw_access_size` and `tb_raw_masked_access_bytes`: every byte
that is stored needs permission, and no other byte. -/
theorem refute_tb_raw_store_bytes :
    let tag := (rawDerived .mut).2
    rawOutcome (rawStore rawStale tag) = some .undefined ∧
      rawOutcome (rawMaskedStore rawStale tag 2) = some .undefined ∧
      rawOutcome (rawMaskedStore rawStale tag 1) = none :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `tb_raw_load_is_checked`: a load is an access too. -/
theorem refute_tb_raw_load_untagged :
    rawOutcome (rawCall tbTwoAllocState (.ptrReadUnaligned .shared rawHalfTy)
        [(.rawPtr .shared rawHalfTy, rawPtr1)] [.ptrTag none] rawHalfTy) =
      some .undefined ∧
    rawOutcome (rawCall tbTwoAllocState (.ptrReadUnaligned .shared rawHalfTy)
        [(.rawPtr .shared rawHalfTy, rawPtr1)] [.ptrTag (some 1)] rawHalfTy) =
      none :=
  ⟨rfl, rfl⟩

/-- Guard `tb_raw_masked_load_is_checked`: as above, for a masked load, which
accesses nothing if the mask is 0. -/
theorem refute_tb_raw_masked_load_untagged :
    let load (mask : Nat) (tag : Option Nat) :=
      rawOutcome (rawCall tbTwoAllocState (.x86 .mm512MaskzLoaduEpi8)
        [(.int .i64 false, .scalar ⟨.i64, false, BitVec.ofNat 128 mask⟩),
          (.rawPtr .shared (.int .i8 true), rawPtr1)]
        [.none, .ptrTag tag] (.simd (.int .i64 true) 8 6))
    load 3 none = some .undefined ∧ load 0 none = none ∧
      load 3 (some 1) = none :=
  ⟨rfl, rfl, rfl⟩

/-- `tbTwoAllocState` with a `Vec<u8>` in allocation 1 that has the buffer 2. -/
private noncomputable def vecState : StateTb :=
  let word (prov : Option AllocId) (n : UInt8) : List AllocByte :=
    .init n prov :: List.replicate 7 (.init 0 prov)
  let vec : Allocation := { tbSliceAlloc1 with
    alignLog2 := 3, bytes := word none 2 ++ word (some 2) 0 ++ word none 2 }
  { tbTwoAllocState with
    mem := { nextAllocId := 3, allocations := [vec, tbSliceAlloc2] }
    tbState := miriInitAllocTree
      (miriInitAllocTree { frames := [], allocTrees := [] } 1 1 24) 2 2 2
    memTags := [⟨1, 8, 2⟩] }

/-- Whether the pointer from `Vec::as_ptr` (`.shared`) or `Vec::as_mut_ptr`
(`.mut`) may be used for `access`. -/
private noncomputable def vecPtrAllows (m : Mutability)
    (access : MiriAccessKind) : Option Bool :=
  match rawCall vecState (.vecAsPtr m rawByteTy)
      [(.ref m (.vec rawByteTy), rawPtr1)] [.ptrTag (some 1)]
      (.rawPtr m rawByteTy) with
  | (.ok (.ptr _) _, tag, st) =>
    match tbAccessMem st (some 2) (tbExtractPtrTag? tag) 0 2 access with
    | .ok _ => some true
    | .error _ => some false
  | _ => none

/-- Guard `tb_vec_as_ptr_read_only`: the pointer from `Vec::as_ptr` may be used
to read the buffer, and not to write it. -/
theorem refute_tb_vec_as_ptr_read_only :
    vecPtrAllows .shared .read = some true ∧
      vecPtrAllows .shared .write = some false ∧
      vecPtrAllows .mut .write = some true :=
  ⟨rfl, rfl, rfl⟩

/-- `vecState`, and the tag of a shared reference to the `Vec`. -/
private noncomputable def vecShared : StateTb × TbTagVal :=
  match tbReborrowVal vecState none .default_ false
      (.ref .shared (.vec rawByteTy)) rawPtr1 (.ptrTag (some 1))
      { isFreeze := true } none with
  | .ok shared => shared
  | .error _ => (vecState, .none)

/-- The faults of `Vec::as_ptr` and `Vec::as_mut_ptr`, if `self` has the tag
`self.2`. -/
private noncomputable def vecFaults (self : StateTb × TbTagVal) :
    List (Option FaultKind) :=
  [Mutability.shared, .mut].map fun m =>
    rawOutcome (rawCall self.1 (.vecAsPtr m rawByteTy)
      [(.ref m (.vec rawByteTy), rawPtr1)] [self.2] (.rawPtr m rawByteTy))

/-- Guards `tb_vec_as_ptr_self` and `tb_vec_as_mut_ptr_self`: these methods read
the `Vec` through `self`, and `as_mut_ptr` takes it by a reference that may
write. -/
theorem refute_tb_vec_self :
    vecFaults (vecState, .ptrTag none) = [some .undefined, some .undefined] ∧
      vecFaults vecShared = [none, some .undefined] ∧
      vecFaults (vecState, .ptrTag (some 1)) = [none, none] :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `tb_vec_as_ptr_mutability`, `tb_vec_as_ptr_elem`, and
`tb_vec_as_ptr_result`: the two methods need matching types. -/
theorem refute_tb_vec_as_ptr_types :
    let call (m : Mutability) (elem : MirTy) (selfMut : Mutability)
        (dst : MirTy) :=
      rawOutcome (rawCall vecState (.vecAsPtr m elem)
        [(.ref selfMut (.vec rawByteTy), rawPtr1)] [.ptrTag (some 1)] dst)
    call .mut rawByteTy .mut (.rawPtr .mut rawByteTy) = none ∧
      call .mut rawByteTy .shared (.rawPtr .mut rawByteTy) =
        some .unsupported ∧
      call .shared .bool .shared (.rawPtr .shared .bool) =
        some .unsupported ∧
      call .shared rawByteTy .shared (.rawPtr .mut rawByteTy) =
        some .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Eight bytes in allocation 1. -/
private noncomputable def rawEight : StateTb :=
  let eight : Allocation := { tbSliceAlloc1 with
    bytes := List.replicate 8 (.init 0 none) }
  { tbTwoAllocState with
    mem := { nextAllocId := 3, allocations := [eight, tbSliceAlloc2] }
    tbState := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 8 }

/-- Guard `tb_raw_access_refuses_pointers`: the rule does not track the tags of
pointers in memory, so it refuses to load or store them, here an `AtomicPtr`. -/
theorem refute_tb_raw_access_of_pointer :
    let ptrTy : MirTy := .atomic (.rawPtr .mut rawByteTy)
    rawOutcome (rawCall rawEight (.ptrReadUnaligned .shared ptrTy)
        [(.rawPtr .shared ptrTy, rawPtr1)] [.ptrTag (some 1)] ptrTy) =
      some .unsupported ∧
    rawOutcome (rawCall rawEight (.ptrReadUnaligned .shared (.int .i64 false))
        [(.rawPtr .shared (.int .i64 false), rawPtr1)] [.ptrTag (some 1)]
        (.int .i64 false)) = none :=
  ⟨rfl, rfl⟩

/-- Guard `tb_raw_access_refuses_fn_pointers`: a function pointer has no tag
that would show whether it is whole, so it is refused as well. -/
theorem refute_tb_raw_access_of_fn_pointer :
    let fnTy : MirTy := .fnPtr 1
    rawOutcome (rawCall rawEight (.ptrWriteUnaligned fnTy)
        [(.rawPtr .mut fnTy, rawPtr1), (fnTy, .ptr ⟨some 0, 1, .isize⟩)]
        [.ptrTag (some 1), .none] .unit) = some .unsupported :=
  rfl

/-- Guards `tb_wrapping_moves_fn_address` and
`tb_wrapping_moves_wide_fn_address`: in a program with function pointers, the
address of a function (in the reserved allocation 0) cannot move to where that
of another one is. -/
theorem refute_tb_wrapping_moves_fn_address :
    let moves (ty : MirTy) (signed : Bool) (p : Val) (op : CoreCallOp) :=
      rawOutcome (rawCall { tbTwoAllocState with run := { fnPtrs := true } } op
        [(.rawPtr .mut ty, p),
          (.int .isize signed, .scalar ⟨.isize, signed, BitVec.ofNat 128 1⟩)]
        [.ptrTag none, .none] (.rawPtr .mut ty))
    let outcomes (aid : Nat) :=
      let thin : Val := .ptr ⟨some aid, 1, .isize⟩
      [.ptrWrappingAdd .mut rawByteTy, .ptrWrappingSub .mut rawByteTy,
          .ptrWrappingByteAdd .mut rawByteTy,
          .ptrWrappingByteSub .mut rawByteTy].map
        (moves rawByteTy false thin) ++
      [.ptrWrappingOffset .mut rawByteTy,
          .ptrWrappingByteOffset .mut rawByteTy].map
        (moves rawByteTy true thin) ++
      [moves (.slice rawByteTy) false (.slicePtr ⟨some aid, 1, .isize⟩ 1)
        (.ptrWrappingByteAdd .mut (.slice rawByteTy))]
    outcomes 0 = List.replicate 7 (some .unsupported) ∧
      outcomes 1 = List.replicate 7 none :=
  ⟨rfl, rfl⟩

/-- Guard `tb_raw_store_clears_tags`: a store overwrites the pointers that were
in the bytes. -/
theorem refute_tb_raw_store_clears_tags :
    let st := { tbTwoAllocState with memTags := [⟨1, 0, 7⟩, ⟨2, 0, 7⟩] }
    (match rawStore st (.ptrTag (some 1)) with
      | (.ok _ _, _, st) => st.memTags.map (fun t => t.allocId)
      | _ => []) = [2] :=
  rfl

/-- Guard `step_v2_neon_tb_memory`: Tree Borrows execution has no rule for the
NEON memory intrinsics or the detector, so they are not pure operations. -/
theorem refute_step_v2_neon_tb_memory :
    isPureValueCoreCallOpTb (.neonLd1 neonU64x2Ty) = false ∧
      isPureValueCoreCallOpTb (.neonSt1 neonU64x2Ty) = false ∧
      isPureValueCoreCallOpTb .neonDetect = false :=
  ⟨rfl, rfl, rfl⟩


/-- A push needs a free slot and the stored buffer tag. A shared
protector on either the last word of that slot or the length word
forbids the corresponding write. The capacity word is read-only. -/
theorem refute_page_plan_push :
    let buffer : Allocation :=
      { allocId := 2, alignLog2 := 3, mutability := .mut,
        bytes := List.replicate 16 (.init 0 none) }
    let handle (len : UInt64) : Allocation :=
      { allocId := 1, alignLog2 := 3, mutability := .mut,
        bytes := encodeVecHandleV2 profileV2TargetEndian ⟨some 2, 0, .isize⟩ 1 len }
    let tb := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 24
    let state (len : UInt64) : StateTb :=
      { frames := [], nextFrameId := 2, nextTag := 3,
        tbState := miriInitAllocTree tb 2 2 16,
        memTags := [⟨1, 8, 2⟩], allocRootTags := [(1, 1), (2, 2)], callerMem := ⟨[]⟩,
        mem := { allocations := [handle len, buffer], nextAllocId := 3 } }
    let push (st : StateTb) :=
      (tbPushRange st ⟨some 1, 0, .isize⟩ (.ptrTag (some 1)) (.range 2 5)).1
    let protect (aid : Nat) (off : UInt64) :=
      match tbBeginTransientSliceCall { implicitWrites := false } { isFreeze := true }
          (state 0) (.ref .shared (.int .isize false)) (.ptr ⟨some aid, off, .isize⟩)
          (.ptrTag (some aid)) with
      | .error _ => CoreCallOutcome.fault .unsupported
      | .ok (_, st, _) => push st
    push (state 1) = .fault .unsupported ∧
    push { state 0 with memTags := [] } = .fault .undefined ∧
    protect 2 8 = .fault .undefined ∧
    protect 1 16 = .fault .undefined ∧
    (match protect 1 0 with
      | .ok .unit m =>
        match loadIndirectV2 m (.range (.int .isize false)) ⟨2, 0⟩ with
        | .ok (some (.range 2 5)) => true
        | _ => false
      | _ => false) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩


/-- Advancing a window reborrows the full suffix. Only the third word
can be disabled here, so the item remains readable in both cases. The
successful step must store the new loan in the advanced cursor. -/
theorem refute_page_plan_window_tail :
    let item := MirTy.ref .shared (.slice (.int .isize false))
    let root := MiriTagEntry.mk 2 (miriNewAccessed .unique .none)
    let child := fun perm => MiriTagEntry.mk 3 (miriNewAccessed perm .none)
    let mem : MemoryState :=
      { nextAllocId := 3
        allocations := [
          { allocId := 1, alignLog2 := 3, mutability := .mut
            bytes := [.init 8 (some 2)] ++
              List.replicate 7 (.init 0 (some 2)) ++ [.init 2 none] ++ List.replicate 7 (.init 0 none) },
          { allocId := 2, alignLog2 := 3, mutability := .mut
            bytes := List.replicate 24 (.init 0 none) }] }
    let step := fun perm =>
      let st : StateTb :=
        { frames := [], nextFrameId := 1, nextTag := 4, mem := mem
          memTags := [⟨1, 0, 3⟩], allocRootTags := [(1, 1), (2, 2)]
          tbState := { frames := [], allocTrees := [{
            allocId := 2, tree := [⟨2, none, [3]⟩, ⟨3, some 2, []⟩]
            segments := [⟨0, 16, [root, child .frozen]⟩,
                         ⟨16, 8, [root, child perm]⟩] }] } }
      tbSharedCursorLoans st mem ⟨1, 0⟩ 16 item
        (.slicePtr ⟨some 2, 0, .isize⟩ 2) (.ptrTag (some 3))
    (match step .frozen, step .disabled with
     | .ok (st, .ptrTag (some 4)), .error .undefined =>
       tbLookupMemTag 1 0 st.memTags == some 5
     | _, _ => false) = true :=
  rfl

private def pagePtr (id : Nat) : PtrVal := ⟨some id, 0, .isize⟩

private def pageCow : MirTy :=
  .adtEnum ⟨1, 24, 3, .isize, true, [0, 1], 0, .i64, false,
    18446744073709551615, 9223372036854775807, .niche 1 0 0 18446744073709551615⟩
    [.struct_ ⟨2, 24, 3, [8]⟩ [.ref .shared (.slice (.int .i8 false))],
     .struct_ ⟨3, 24, 3, [0]⟩ [.vec (.int .i8 false)]]

private def pageSome (e : MirTy) (size : Nat) : MirTy :=
  .adtEnum ⟨4, size, 3, .isize, true, [0, 1], 0, .isize, false,
    0, 18446744073709551615, .niche 1 0 0 0⟩
    [.struct_ ⟨5, size, 3, []⟩ [], .struct_ ⟨6, size, 3, [0]⟩ [e]]

private noncomputable def bufferBytes (ty : MirTy) (v : Val) : List AllocByte :=
  match encodeValV2 profileV2TargetEndian ty v with
  | .ok bs => bs
  | .error _ => []

private noncomputable def pageState (bufferAlign : Nat) (a b : List AllocByte)
    (tags : List MemPtrTag) : StateTb :=
  let first : Allocation := { allocId := 1, alignLog2 := 3, mutability := .mut, bytes := a }
  let second : Allocation := { allocId := 2, alignLog2 := bufferAlign, mutability := .mut, bytes := b }
  let third : Allocation :=
    { allocId := 3, alignLog2 := 0, mutability := .shared, bytes := [.init 88 none] }
  let tb := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 a.length
  { frames := [], nextFrameId := 1, nextTag := 4, memTags := tags,
    tbState := miriInitAllocTree (miriInitAllocTree tb 2 2 b.length) 3 3 1,
    allocRootTags := [(1, 1), (2, 2), (3, 3)], callerMem := ⟨[]⟩,
    mem := { allocations := [first, second, third], nextAllocId := 4 } }

private noncomputable def cowInput : StateTb :=
  let v := Val.vec (pagePtr 2) 2 1
  pageState 0 (bufferBytes pageCow (.adtVal 1 (.tuple [v])))
    [.init 41 none, .uninit] [⟨1, 8, 2⟩]

private noncomputable def originalByteView : Bool :=
  match tbReadByteCow cowInput pageCow (pagePtr 1) (.ptrTag (some 1)) with
  | .ok (_, true, p, len, .ptrTag (some 2)) =>
    Nat.beq (p.allocId.getD 0) 2 && Nat.beq len.toNat 1
  | _ => false

private noncomputable def freshByteCopy :
    CoreCallOutcome × TbTagVal × StateTb → Bool
  | (.ok (.adtVal 1 (.tuple [.vec p cap len])) m, .some (.seq [.ptrTag (some t)]), s) =>
    Nat.beq cap.toNat 1 && Nat.beq len.toNat 1 &&
      match p.allocId, tbLookupRootTag 4 s.allocRootTags, findAllocation 4 m.allocations with
      | some 4, some root, some a => Nat.beq root t &&
        match a.bytes with
        | [.init n none] => Nat.beq n.toNat 41
        | _ => false
      | _, _, _ => false
  | _ => false

private noncomputable def missingBufferTag : CoreCallOutcome → Bool
  | .fault .undefined => true
  | _ => false

/-- Reading a Cow preserves the buffer tag. Cloning only copies the
initialized prefix to a fresh allocation with its own tag. -/
theorem refute_page_builder_cow :
    originalByteView = true ∧
    missingBufferTag (tbCloneOwnedBytes cowInput (pagePtr 2) 1 (.ptrTag none)).1 = true ∧
    freshByteCopy (tbCloneOwnedBytes cowInput (pagePtr 2) 1
      (.ptrTag (some 2))) = true :=
  ⟨rfl, rfl, rfl⟩

private noncomputable def adapterInput (n i : Nat) :
    Except FaultKind (Option (Val × TbTagVal)) :=
  let zst := MirTy.struct_ ⟨10, 0, 0, []⟩ []
  let map := MirTy.struct_ ⟨4294967298, 24, 3, [0, 16, 24]⟩
    [.ref .shared (.slice pageCow), .int .isize false, zst]
  let cow := Val.adtVal 0 (.tuple [.slicePtr (pagePtr 3) 1])
  let cursor := Val.tuple [.slicePtr (pagePtr 2) 1, usizeScalarVal n, .tuple []]
  let st := pageState 3 (bufferBytes map cursor) (bufferBytes pageCow cow)
    [⟨1, 0, 2⟩, ⟨2, 8, 3⟩]
  tbCowMapInput st.mem map cursor (.seq [.ptrTag (some 2), .none, .none]) i

private noncomputable def cursorExhausted :
    CoreCallOutcome × TbTagVal × StateTb → Bool
  | (.ok (.adtVal 0 (.tuple [])) _, .none, _) => true
  | _ => false

private noncomputable def adapterFields :
    CoreCallOutcome × TbTagVal × StateTb → Option (Nat × Nat)
  | (.ok (.tuple [_, .scalar n]) _, .seq [.ptrTag (some t), .none], _)
  | (.ok (.tuple [_, .scalar n, .tuple []]) _,
      .seq [.ptrTag (some t), .none, .none], _) => some (n.bits.toNat, t)
  | _ => none

/-- Keep the bound and slice tag across Take and Map. A bound below
the slice length stops early. A larger one cannot pass the end. -/
theorem refute_page_builder_mapped :
    let word := MirTy.int .isize false
    let zst := MirTy.struct_ ⟨10, 0, 0, []⟩ []
    let view := MirTy.ref .shared (.slice pageCow)
    let it := MirTy.struct_ ⟨4294967296, 16, 3, [0]⟩ [view]
    let take := MirTy.struct_ ⟨4294967297, 24, 3, [0, 16]⟩ [view, word]
    let map := MirTy.struct_ ⟨4294967298, 24, 3, [0, 16, 24]⟩ [view, word, zst]
    let s := Val.slicePtr (pagePtr 2) 1
    let tag := TbTagVal.ptrTag (some 2)
    let limit := usizeScalarVal 3
    let cow := Val.adtVal 0 (.tuple [.slicePtr (pagePtr 3) 1])
    let st := pageState 3 [] (bufferBytes pageCow cow) [⟨2, 8, 3⟩]
    let run := execCoreCallTb { implicitWrites := false } 0 { isFreeze := true }
    let taken := run st .sliceTake [(it, .tuple [s]), (word, limit)]
      [.seq [tag], .none] take
    let mapped := match taken with
      | (.ok v _, t, next) =>
        adapterFields (run next .sliceMap [(take, v), (zst, .tuple [])] [t, .none] map)
      | _ => none
    adapterFields taken = some (3, 2) ∧ mapped = some (3, 2) ∧
    adapterInput 0 0 = .ok none ∧
    adapterInput 3 0 = .ok (some (.ptr (pagePtr 2), .ptrTag (some 2))) ∧
    adapterInput 3 1 = .ok none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private noncomputable def initialPairs :
    CoreCallOutcome × TbTagVal × StateTb → Bool
  | (.ok (.tuple [.vec p cap len, .scalar i]) _, .seq [.ptrTag (some 2), .none], _) =>
    Nat.beq (p.allocId.getD 0) 2 && Nat.beq cap.toNat 2 &&
      Nat.beq len.toNat 1 && Nat.beq i.bits.toNat 0
  | _ => false

private noncomputable def pairTags :
    CoreCallOutcome × TbTagVal × StateTb → Bool
  | (.ok (.adtVal 1 _) _, .some (.seq [.seq [.ptrTag (some 3), .ptrTag (some 4)]]), _) =>
    true
  | _ => false

/-- Moving into a cursor preserves capacity and starts at zero.
A successful next advances once and loads both slice tags.
Exhaustion returns None without a second read of the allocation. -/
theorem refute_page_builder_pairs :
    let slice := MirTy.ref .shared (.slice (.int .i8 false))
    let pair := MirTy.struct_ ⟨11, 32, 3, [0, 16]⟩ [slice, slice]
    let it := MirTy.struct_ ⟨4294967299, 32, 3, [0, 24]⟩ [.vec pair, .int .isize false]
    let vec := Val.vec (pagePtr 2) 2 1
    let tag := TbTagVal.ptrTag (some 2)
    let entry := Val.tuple [.slicePtr (pagePtr 3) 1, .slicePtr (pagePtr 4) 1]
    let cursor := Val.tuple [vec, usizeScalarVal 0]
    let base := pageState 3 (bufferBytes it cursor)
      (bufferBytes pair entry ++ List.replicate 32 .uninit)
      [⟨1, 8, 2⟩, ⟨2, 0, 3⟩, ⟨2, 16, 4⟩]
    let fourth : Allocation :=
      { allocId := 4, alignLog2 := 0, mutability := .shared, bytes := [.init 89 none] }
    let st := { base with nextTag := 5
                          tbState := miriInitAllocTree base.tbState 4 4 1
                          allocRootTags := (4, 4) :: base.allocRootTags
                          mem := { allocations := fourth :: base.mem.allocations
                                   nextAllocId := 5 } }
    let start := execCoreCallTb { implicitWrites := false } 0 { isFreeze := true }
      st .vecIntoIter [(.vec pair, vec)] [tag] it
    let next := fun state => tbNextBytePair state it (pagePtr 1)
      (.ptrTag (some 1)) (pageSome pair 32)
    initialPairs start = true ∧
    pairTags (next st) = true ∧
    missingBufferTag (next { st with memTags := [] }).1 = true ∧
    cursorExhausted (next (next st).2.2) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The preallocated prefix survives resize. Growth through a missing
buffer tag is undefined, and reallocating is outside this fragment. -/
theorem refute_page_builder_resize :
    let v := Val.vec (pagePtr 2) 2 1
    let resize := fun (tags : List MemPtrTag) (n : UInt64) =>
      let st := pageState 0 (bufferBytes (.vec (.int .i8 false)) v)
        [.init 41 none, .uninit] tags
      (tbResizeBytes st (pagePtr 1) (.ptrTag (some 1)) n
        (.scalar ⟨.i8, false, 73⟩)).1
    let tags : List MemPtrTag := [⟨1, 8, 2⟩]
    let resized := match resize tags 2 with
      | .ok _ m =>
        match (findAllocation 2 m.allocations).map Allocation.bytes with
        | some [.init 41 none, .init 73 none] => true
        | _ => false
      | _ => false
    resized = true ∧
    resize tags 3 = .fault .unsupported ∧
    resize [] 2 = .fault .undefined :=
  ⟨rfl, rfl, rfl⟩

/-- A vector can hold a borrowed key beside an owned one. Check the
borrow's lifetime and keep it disjoint from the owned buffer. -/
theorem refute_page_builder_borrows :
    let state := fun p n =>
      let a := bufferBytes pageCow (.adtVal 0 (.tuple [.slicePtr p n]))
      let b := bufferBytes pageCow (.adtVal 1 (.tuple [.vec (pagePtr 2) 2 1]))
      (pageState 0 (a ++ b) [.init 41 none, .uninit] []).mem
    let tys := [MirTy.vec pageCow]
    let vs := [Val.vec (pagePtr 1) 2 2]
    let tm : TbTypeMeta := { localFacts := [] }
    let ok := fun p n => entryRefsValidTb tm (state p n) 1 tys vs
    let spans := fun id n =>
      spansPairwiseDisjoint (tbEntryValueSpans tm (state (pagePtr id) n) 1 tys vs)
    ok (pagePtr 3) 1 = true ∧ ok (pagePtr 2) 1 = false ∧
    ok (pagePtr 4) 1 = false ∧ spans 3 1 = true ∧ spans 2 1 = false ∧
    spans 2 0 = true ∧ ok (pagePtr 2) 0 = false ∧
    ok (pagePtr 3) 0 = true ∧ ok ⟨none, 1, .isize⟩ 0 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Check the active payload's embedded borrows even when an Option
carries the buffer owner. A separate mutable byte may not overlap them. -/
theorem refute_page_option_owner :
    let byte := MirTy.int .i8 false
    let slice := MirTy.ref .shared (.slice byte)
    let pair := MirTy.struct_ ⟨11, 32, 3, [0, 16]⟩ [slice, slice]
    let mem := fun id =>
      let v := Val.tuple [.slicePtr (pagePtr id) 1, .slicePtr (pagePtr 3) 1]
      (pageState 0 (bufferBytes pair v) [.init 12 none] []).mem
    let tys := [MirTy.option (.vec pair), .ref .mut byte]
    let vs := fun v => [Val.optionVal v, .ptr (pagePtr 2)]
    let someV := some (Val.vec (pagePtr 1) 1 1)
    let valid := fun id v => entryRefsValidTb {} (mem id) 1 tys (vs v)
    let disjoint := fun id v =>
      spansPairwiseDisjoint (tbEntryValueSpans {} (mem id) 1 tys (vs v))
    valid 3 someV = true ∧ valid 4 someV = false ∧ valid 4 none = true ∧
    disjoint 3 someV = true ∧ disjoint 2 someV = false ∧ disjoint 2 none = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The lowered UnsafeCell has a struct layout. Only the non-Freeze
map distinguishes it from a struct requiring initialized bytes. The
absent variant neither reads the pointee nor borrows it. -/
theorem refute_page_option_freeze :
    let st := pageState 0 [] [.uninit] []
    let cell := MirTy.struct_ ⟨17, 1, 0, [0]⟩ [.int .i8 false]
    let arg := MirTy.ref .shared cell
    let opt := MirTy.option arg
    let facts : MiriTypeFacts := { isFreeze := false }
    let tm : TbTypeMeta := { localFacts := [(0, facts), (1, facts)] }
    let x := Val.ptr (pagePtr 2)
    let v := Val.optionVal (some x)
    let tag := TbTagVal.some (.ptrTag (some 2))
    let retag := fun value =>
      match value, tbReborrowVal st none .default_ false opt value tag facts none with
      | .optionVal (some _), .ok (_, .some (.ptrTag (some n))) => Nat.blt 3 n
      | .optionVal none, .ok (_, .none) => true
      | _, _ => false
    let run := fun value =>
      execCoreCallTb tm 0 facts st (.optionUnwrap arg) [(opt, value)] [tag] arg
    let nested := execCoreCallTb tm 0 facts st (.optionUnwrap opt)
      [(.option opt, .optionVal (some v))] [.some tag] opt
    let view := MirTy.struct_ ⟨18, 8, 3, [0]⟩ [arg]
    let fields : TbTypeMeta := { structFieldFacts := [((18, 0), facts)] }
    let wrapped := Val.optionVal (some (.tuple [x]))
    let moved := execCoreCallTb fields 0 { isFreeze := true } st (.optionUnwrap view)
      [(.option view, wrapped)] [.some (.seq [.ptrTag (some 2)])] view
    (match nested with
     | (.ok (.optionVal (some (.ptr p))) _, .some (.ptrTag (some n)), out) =>
       Nat.beq (p.allocId.getD 0) 2 && Nat.blt 4 n && out.tbState.frames.isEmpty
     | _ => false) = true ∧
    (match moved with
     | (.ok (.tuple [.ptr p]) _, .seq [.ptrTag (some n)], out) =>
       Nat.beq (p.allocId.getD 0) 2 && Nat.blt 4 n && out.tbState.frames.isEmpty
     | _ => false) = true ∧
    entryRefsValidTb fields st.mem 1 [.option view] [wrapped] = true ∧
    entryRefsValidTb {} st.mem 1 [.option view] [wrapped] = false ∧
    entryRefsValidTb tm st.mem 1 [.option opt] [.optionVal (some v)] = true ∧
    entryRefsValidTb tm st.mem 1 [.option opt] [.optionVal (some (.optionVal none))] = true ∧
    tbOptionFactsOk (.option (.tuple [arg, arg])) facts = false ∧
    entryRefsValidTb tm st.mem 1 [opt] [v] = true ∧
    entryRefsValidTb {} st.mem 1 [opt] [v] = false ∧
    entryRefsValidTb tm st.mem 1 [opt] [.optionVal none] = true ∧
    retag v = true ∧ retag (.optionVal none) = true ∧
    (match run v with
     | (.ok (.ptr p) _, .ptrTag (some n), out) =>
       Nat.beq (p.allocId.getD 0) 2 && Nat.blt 4 n && out.tbState.frames.isEmpty
     | _ => false) = true ∧
    (match run (.optionVal none) with
     | (.panicked, .none, _) => true
     | _ => false) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A valid outer slot does not establish the validity of its contents.
Follow the inner reference only for Some. -/
theorem refute_page_option_nested :
    let inner := MirTy.ref .mut (.int .i8 false)
    let mem := fun id =>
      (pageState 0 (bufferBytes inner (.ptr (pagePtr id))) [.init 1 none] []).mem
    let ok := fun id v => entryRefsValidTb {} (mem id) 1
      [.option (.ref .mut inner)] [.optionVal v]
    let p := some (Val.ptr (pagePtr 1))
    ok 2 p = true ∧ ok 4 p = false ∧ ok 4 none = true :=
  ⟨rfl, rfl, rfl⟩

/-- Neither the pair vector nor its peer occupies any bytes. Their
allocation identities must still be distinct. The Cow vector owns
both its outer buffer and the allocation of an active Owned key. -/
theorem refute_page_builder_roots :
    let byte := MirTy.int .i8 false
    let slice := MirTy.ref .shared (.slice byte)
    let pair := MirTy.struct_ ⟨11, 32, 3, [0, 16]⟩ [slice, slice]
    let mem := (pageState 3 [] [] []).mem
    let empty := fun id => Val.vec (pagePtr id) 0 0
    let handles := fun id => [empty 1, empty id]
    let tys := [MirTy.vec pair, .vec pair]
    let cow := cowInput.mem
    let v := Val.vec (pagePtr 1) 1 1
    ownedTreeOkV2 mem tys (handles 1) = false ∧
    ownedTreeOkV2 mem tys (handles 2) = true ∧
    ownedTreeOkWithVTablesV2 [] mem tys (handles 1) = false ∧
    ownedTreeOkV2 cow [.vec pageCow] [v] = true ∧
    ownedTreeOkV2 cow [.vec pageCow, .vec byte] [v, empty 2] = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A shared Cow slice can read an owned buffer in read-only caller
memory. Passing the vector by value requires a writable buffer. -/
theorem refute_page_builder_read_only :
    let input := bufferBytes pageCow (.adtVal 1 (.tuple [.vec (pagePtr 3) 1 1]))
    let m := (pageState 3 input [] []).mem
    let tm : TbTypeMeta := { localFacts := [] }
    entryRefsValidTb tm m 1 [.ref .shared (.slice pageCow)]
      [.slicePtr (pagePtr 1) 1] = true ∧
    entryRefsValidTb tm m 1 [.vec pageCow] [.vec (pagePtr 1) 1 1] = false :=
  ⟨rfl, rfl⟩

/-- The forwarded parameter must borrow through the tag from the slot.
The slot and referent are in distinct allocations. The pointer bits on
their own cannot supply either tag. -/
theorem refute_page_byte_slice_cmp_tags :
    let s := MirTy.ref .shared (.slice (.int .i8 false))
    let r := (MirTy.ref .shared s, Val.ptr (pagePtr 1))
    let st := pageState 0 (bufferBytes s (.slicePtr (pagePtr 2) 1))
      [.init 255 none] [⟨1, 0, 2⟩]
    let run := fun tags tag =>
      match miriBeginFrame st.tbState 1 with
      | .err _ _ => false
      | .ok tb =>
        match tbByteCmpTag { implicitWrites := true } 1
            { st with tbState := tb, nextFrameId := 2, memTags := tags }
            true r (.ptrTag tag) with
        | .ok (_, .ptrTag (some 4)) => true
        | _ => false
    run st.memTags (some 1) = true ∧
    run [] (some 1) = false ∧ run st.memTags none = false :=
  ⟨rfl, rfl, rfl⟩

/-- AsRef returns a fresh loan that survives the input protector. -/
theorem refute_page_array_as_slice_reborrow :
    let elem := MirTy.int .i8 false
    let run := execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
      tbTwoAllocState .arrayAsSlice
      [(.ref .shared (.array elem 2), .ptr (pagePtr 1))] [.ptrTag (some 1)]
      (.ref .shared (.slice elem))
    (match run with
     | (.ok (.slicePtr _ 2) _, .ptrTag (some 4), st) =>
       match tbAccessMem st (some 1) (some 4) 0 2 .read with
       | .ok _ => st.tbState.frames.isEmpty
       | .error _ => false
     | _ => false) = true :=
  rfl

private def slice : MirTy := .ref .shared (.slice (.int .i8 false))

private def bytes : MirTy := .vec (.int .i8 false)

private def borrowed : Val := .adtVal 0 (.tuple [.slicePtr (pagePtr 2) 1])

private def owned : Val := .adtVal 1 (.tuple [.vec (pagePtr 2) 2 1])

private noncomputable def copied : CoreCallOutcome → Bool
  | .ok (.vec p 1 1) m =>
    match p.allocId, findAllocation 4 m.allocations with
    | some 4, some a =>
      match a.bytes with
      | [.init 41 none] => true
      | _ => false
    | _, _ => false
  | _ => false

private noncomputable def runTb (op : CoreCallOp) (ty : MirTy) (v : Val)
    (tag : TbTagVal) (dst : MirTy) :=
  execCoreCallTb { implicitWrites := true } 0 { isFreeze := true } cowInput
    op [(ty, v)] [tag] dst

private noncomputable def withTag (n : Option Nat) : TbTagVal :=
  .some (.seq [.ptrTag n])

private noncomputable def missing : CoreCallOutcome → Bool
  | .fault .undefined => true
  | _ => false

/-- The owning tag moves in and out with the buffer. Missing provenance
cannot be repaired by constructing a new enum. -/
theorem refute_page_cow_from_vec_tag :
    let v := Val.vec (pagePtr 2) 2 1
    let tag := TbTagVal.ptrTag (some 2)
    let ok := fun t => runTb .cowFromVec bytes v t pageCow
    let moved := fun t => runTb .cowIntoOwned pageCow owned t bytes
    (ok tag).2.1 = withTag (some 2) ∧
    (moved (withTag (some 2))).2.1 = tag ∧
    missing (ok (.ptrTag none)).1 = true ∧
    missing (moved (withTag none)).1 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

private noncomputable def sharedView :
    CoreCallOutcome × TbTagVal × StateTb → Bool
  | (.ok (.adtVal 0 (.tuple [.slicePtr p 1])) _, .some (.seq [.ptrTag t]), s) =>
    Nat.beq (p.allocId.getD 0) 2 && Nat.blt 3 (t.getD 0) && s.tbState.frames.isEmpty &&
      match tbAccessMem s (some 2) t 0 1 .read with
      | .ok _ => true
      | .error _ => false
  | _ => false

/-- Retain the original allocation and a fresh usable tag for the view.
Copying from it reads one byte through a valid tag. -/
theorem refute_page_cow_from_slice_tag :
    let make := fun tag =>
      runTb .cowFromSlice slice (.slicePtr (pagePtr 2) 1) tag pageCow
    let copy := fun tag => runTb .cowIntoOwned pageCow borrowed tag bytes
    sharedView (make (.ptrTag (some 2))) = true ∧
    missing (make (.ptrTag none)).1 = true ∧
    copied (copy (withTag (some 2))).1 = true ∧
    missing (copy (withTag none)).1 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

private def keyBound (t : MirTy) (size : Nat) : MirTy :=
  .adtEnum ⟨11, size, 3, .isize, true, [0, 1, 2], 0, .i64, false, 0, 2, .direct⟩
    [.struct_ ⟨12, size, 3, [8]⟩ [t], .struct_ ⟨13, size, 3, [8]⟩ [t],
     .struct_ ⟨14, size, 3, []⟩ []]

/-- Unlike Profile v2, Tree Borrows can validate a mutable receiver
with a borrowed key. An empty key keeps its shared allocation root. -/
theorem page_mutable_bound_key :
    let ty := keyBound slice 24
    let empty := Val.adtVal 0 (.tuple [.slicePtr (pagePtr 2) 0])
    let m := (pageState 0 (bufferBytes ty empty) [] [⟨1, 8, 2⟩]).mem
    let slot := Val.ptr (pagePtr 1)
    let arg := MirTy.ref .mut ty
    isSupportedTbLocalTy arg = true ∧
    entryRefsValidTb { implicitWrites := false } m 1 [arg] [slot] = true ∧
    ownedTreeOkV2 m [arg, bytes] [slot, .vec (pagePtr 2) 0 0] = false :=
  ⟨rfl, rfl, rfl⟩

/-- The returned pointer must designate the field of the receiver. A
slice stored there has a separate tag on another allocation. -/
theorem refute_page_bound_as_ref_tag :
    let ty := keyBound slice 24
    let dst := keyBound (.ref .shared slice) 16
    let st := pageState 0 (bufferBytes ty borrowed) [.init 9 none] [⟨1, 8, 2⟩]
    let run := execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
      st .boundAsRef [(.ref .shared ty, .ptr (pagePtr 1))] [.ptrTag (some 1)] dst
    (match run with
     | (.ok (.adtVal 0 (.tuple [.ptr p])) _, .some (.seq [.ptrTag (some t)]), s) =>
       Nat.beq (p.allocId.getD 0) 1 && Nat.beq p.offsetBytes.toNat 8 &&
         Nat.blt 4 t && s.tbState.frames.isEmpty &&
         match tbAccessMem s (some 1) (some t) 8 16 .read with
         | .ok _ => true
         | .error _ => false
     | _ => false) = true :=
  by decide +kernel

/-- The full-range view uses the buffer's tag and initialized length. -/
theorem refute_page_vec_index_full_tag :
    let v := Val.vec (pagePtr 2) 2 1
    let st := pageState 0 (bufferBytes bytes v)
      [.init 9 none, .uninit] [⟨1, 8, 2⟩]
    let run := execCoreCallTb { implicitWrites := true } 0 { isFreeze := true }
      st .vecIndexFull [(.ref .shared bytes, .ptr (pagePtr 1)),
        (.struct_ ⟨16, 0, 0, []⟩ [], .tuple [])] [.ptrTag (some 1), .seq []] slice
    (match run with
     | (.ok (.slicePtr p 1) _, .ptrTag (some t), s) =>
       Nat.beq (p.allocId.getD 0) 2 && Nat.blt 4 t && s.tbState.frames.isEmpty &&
         match tbAccessMem s (some 2) (some t) 0 1 .read with
         | .ok _ => true
         | .error _ => false
     | _ => false) = true :=
  by decide +kernel

private def messageTy : MirTy :=
  .struct_ ⟨8589934592, 24, 3, [0]⟩ [bytes]

/-- Owned bytes get the fresh buffer's tag. Views reborrow the vector
buffer, leaving the UTF-8 string's allocation and length unchanged. -/
theorem refute_page_error_string_tag :
    let recv := Val.ptr (pagePtr 1)
    let run := runTb .stringAsStr (.ref .shared messageTy) recv
      (.ptrTag (some 1)) (.ref .shared .str)
    let made := runTb .strToString (.ref .shared .str)
      (.slicePtr (pagePtr 2) 1) (.ptrTag (some 2)) messageTy
    ((match run with
      | (.ok (.slicePtr p 1) _, .ptrTag (some t), s) =>
        Nat.beq (p.allocId.getD 0) 2 && Nat.blt 4 t &&
          s.tbState.frames.isEmpty &&
          match tbAccessMem s (some 2) (some t) 0 1 .read with
          | .ok _ => true
          | .error _ => false
      | _ => false) &&
     (match made with
      | (.ok (.tuple [v]) m, .seq [.ptrTag (some t)], s) =>
        copied (.ok v m) && s.tbState.frames.isEmpty &&
          match tbAccessMem s (some 4) (some t) 0 1 .read with
          | .ok _ => true
          | .error _ => false
      | _ => false)) = true :=
  by decide +kernel

private def twoArms (id size : Nat) (ok err : MirTy) : MirTy :=
  .adtEnum ⟨id, size, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨id + 1, size, 3, [8]⟩ [ok], .struct_ ⟨id + 2, size, 3, [8]⟩ [err]]

/-- Branch puts the tagged Err inside Break. FromResidual extracts it
with the same unique buffer owner, even though the Ok type changes. -/
theorem refute_page_error_branch_tag :
    let err := Val.adtVal 1 (.tuple [.tuple [.vec (pagePtr 2) 2 1]])
    let ok := MirTy.int .isize false
    let tag := TbTagVal.some (.seq [.seq [.ptrTag (some 2)]])
    let residual := twoArms 74 32 .never messageTy
    let flow := twoArms 77 40 ok residual
    let res := runTb (.tryBranchResult ok messageTy) (twoArms 80 32 ok messageTy)
      err tag flow
    let moved := runTb (.fromResidualResult .unit messageTy) residual
      err tag (twoArms 83 32 .unit messageTy)
    layoutOfTyV2 residual = some ⟨32, 3⟩ ∧ layoutOfTyV2 flow = some ⟨40, 3⟩ ∧
    res.2.1 = .some (.seq [tag]) ∧ moved.2.1 = tag :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- An opaque location plus a fieldless alternative has no buffer. A
borrowed Ok still needs a live tag through Try::branch. Err carries its
location through Break without reading the location as a local pointer. -/
theorem refute_page_error_shared_ok :
    let ok := MirTy.ref .shared (.int .i8 false)
    let err := MirTy.adtEnum
      ⟨90, 8, 3, .isize, true, [0, 1], 0, .isize, false,
        0, 18446744073709551615, .niche 0 1 1 0⟩
      [.struct_ ⟨91, 8, 3, [0]⟩ [.opaquePanicLocation], .struct_ ⟨92, 8, 3, []⟩ []]
    let src := twoArms 93 16 ok err
    let dst := twoArms 96 24 ok (twoArms 99 16 .never err)
    let run := fun v tag => runTb (.tryBranchResult ok err) src v tag dst
    let good := Val.adtVal 0 (.tuple [.ptr (pagePtr 2)])
    let loc := Val.ptr ⟨some 0, 7, .isize⟩
    let bad := Val.adtVal 1 (.tuple [.adtVal 0 (.tuple [loc])])
    let tag := TbTagVal.some (.seq [.ptrTag (some 2)])
    let loan := match run good tag with
      | (.ok (.adtVal 0 (.tuple [.ptr p])) _, .some (.seq [.ptrTag (some n)]), out) =>
        Nat.beq (p.allocId.getD 0) 2 && Nat.blt 4 n && out.tbState.frames.isEmpty
      | _ => false
    let missing := match run good .none with
      | (.fault .undefined, _, _) => true
      | _ => false
    let moved := match run bad .none with
      | (.ok (.adtVal 1 (.tuple [.adtVal 1 (.tuple [.adtVal 0 (.tuple [.ptr p])])])) _, _, out) =>
        Nat.beq p.offsetBytes.toNat 7 && out.tbState.frames.isEmpty
      | _ => false
    let view := MirTy.struct_ ⟨102, 8, 3, [0]⟩ [ok]
    let nested := fun v t => runTb (.tryBranchResult view err)
      (twoArms 103 16 view err) v t (twoArms 106 24 view (twoArms 109 16 .never err))
    let wrapped := Val.adtVal 0 (.tuple [.tuple [.ptr (pagePtr 2)]])
    let active := match nested wrapped (.some (.seq [.seq [.ptrTag (some 2)]])) with
      | (.ok (.adtVal 0 (.tuple [.tuple [.ptr p]])) _,
          .some (.seq [.seq [.ptrTag (some n)]]), out) =>
        Nat.beq (p.allocId.getD 0) 2 && Nat.blt 4 n && out.tbState.frames.isEmpty
      | _ => false
    let absent := match nested wrapped .none with
      | (.fault .undefined, _, _) => true
      | _ => false
    let skipped := match nested bad .none with
      | (.ok (.adtVal 1 (.tuple [.adtVal 1 (.tuple [.adtVal 0 (.tuple [.ptr p])])])) _, _, out) =>
        Nat.beq p.offsetBytes.toNat 7 && out.tbState.frames.isEmpty
      | _ => false
    (loan && missing && moved && active && absent && skipped) = true :=
  by decide +kernel

/-- A byte view of a string retains a shared loan on its source. -/
theorem refute_page_error_bytes_tag :
    let res := runTb .strAsBytes (.ref .shared .str) (.slicePtr (pagePtr 2) 1)
      (.ptrTag (some 2)) slice
    (match res with
      | (.ok (.slicePtr p 1) _, .ptrTag (some t), s) =>
        Nat.beq (p.allocId.getD 0) 2 && Nat.blt 4 t && s.tbState.frames.isEmpty
      | _ => false) = true :=
  by decide +kernel

/-- Guard `ref_holders_tb_contract`: Tree Borrows refuses `size_of_val(&word)`
for a `word: Word` of type `struct Word<'a>(&'a mut u64)`, whose contract
follows the stored reference. A reference that is no longer live is undefined
there, as for any other type. -/
theorem refute_tb_ref_holder_calls :
    let u64 : MirTy := .int .i64 false
    let word : MirTy := .struct_ ⟨11, 8, 3, [0]⟩ [.ref .mut u64]
    let slot (aid target : AllocId) (live : Bool) : Allocation :=
      { allocId := aid, alignLog2 := 3, mutability := .mut, live := live
        bytes := List.replicate 8 (.init 0 (some target)) }
    let run (ty : MirTy) (live : Bool) : CoreCallOutcome :=
      let st : StateTb := {
        frames := []
        nextFrameId := 1
        nextTag := 1
        tbState := { frames := [], allocTrees := [] }
        memTags := []
        allocRootTags := []
        callerMem := ⟨[]⟩
        mem := { nextAllocId := 4, allocations := [slot 2 3 live, slot 3 3 true] }
      }
      let st1 := tbRegisterMissingAllocs st st.mem.allocations
      let p : Val := .ptr ⟨some 2, 0, .isize⟩
      (execCoreCallTb {} 0 { isFreeze := true } st1 (.memSizeOfVal ty)
        [(.ref .shared ty, p)] [tbStampValFromRoots st1.allocRootTags p]
        (.int .isize false)).1
    run word true = .fault .unsupported ∧
    run word false = .fault .undefined ∧
    (match run (.ref .mut u64) true with
      | .ok (.scalar v) _ => Nat.beq v.bits.toNat 8
      | _ => false) = true :=
  ⟨rfl, rfl, rfl⟩

/-- What `op` gives for the argument `v : ty` in Tree Borrows. Allocation 2
holds a pointer to allocation 3, which points to itself. -/
private noncomputable def runHolderTb (op : CoreCallOp) (ty : MirTy) (v : Val)
    (dst : MirTy) : CoreCallOutcome :=
  let slot (aid : AllocId) : Allocation :=
    { allocId := aid, alignLog2 := 3, mutability := .mut
      bytes := List.replicate 8 (.init 0 (some 3)) }
  let st : StateTb := {
    frames := []
    nextFrameId := 1
    nextTag := 1
    tbState := { frames := [], allocTrees := [] }
    memTags := []
    allocRootTags := []
    callerMem := ⟨[]⟩
    mem := { nextAllocId := 4, allocations := [slot 2, slot 3] }
  }
  let st1 := tbRegisterMissingAllocs st st.mem.allocations
  (execCoreCallTb {} 0 { isFreeze := true } st1 op [(ty, v)]
    [tbStampValFromRoots st1.allocRootTags v] dst).1

/-- Guard `ref_holders_tb_branch`: in Tree Borrows, `?` does not pass on a valid
`&word` for a `word: Word` of type `struct Word<'a>(&'a u64)`, because its
contract follows the reference stored there. It passes on a `&[u64; 1]`. -/
theorem refute_tb_ref_holder_branch :
    let u64 : MirTy := .int .i64 false
    let word : MirTy := .struct_ ⟨11, 8, 3, [0]⟩ [.ref .shared u64]
    let run (ok : MirTy) : CoreCallOutcome :=
      runHolderTb (.tryBranchResult ok .bool) (twoArms 90 16 ok .bool)
        (.adtVal 0 (.tuple [.ptr ⟨some 2, 0, .isize⟩]))
        (twoArms 93 16 ok (twoArms 96 16 .never .bool))
    run (.ref .shared word) = .fault .unsupported ∧
    (match run (.ref .shared (.array u64 1)) with
      | .ok (.adtVal 0 _) _ => true
      | _ => false) = true :=
  ⟨rfl, rfl⟩

/-- Guard `ref_holders_tb_query`: in Tree Borrows, `Option::is_some` refuses a
reference to a payload enum with a reference, which its contract would follow.
It answers for a payload without one. -/
theorem refute_tb_ref_holder_query :
    let u64 : MirTy := .int .i64 false
    let run (payload : MirTy) : CoreCallOutcome :=
      runHolderTb (.optionIsSome payload) (.ref .shared (pageSome payload 8))
        (.ptr ⟨some 2, 0, .isize⟩) .bool
    run (.ref .shared u64) = .fault .unsupported ∧
    (match run u64 with
      | .ok (.bool answer) _ => answer
      | _ => false) = true :=
  ⟨rfl, rfl⟩

/-- Guard `ref_holders_tb_size`: Tree Borrows has the size of a `bool`, but not
of an `Option<&bool>` that is not a payload enum. -/
theorem refute_tb_size_only_sequential :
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
    let run (ty : MirTy) : CoreCallOutcome :=
      (execCoreCallTb {} 0 { isFreeze := true } st (.memSizeOf ty) [] []
        (.int .isize false)).1
    run (.option (.ref .shared .bool)) = .fault .unsupported ∧
    run .bool = .ok (.scalar ⟨.isize, false, 1⟩) st.mem :=
  ⟨rfl, rfl⟩

end GuardMutation
