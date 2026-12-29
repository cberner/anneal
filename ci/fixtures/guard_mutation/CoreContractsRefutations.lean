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
import Trusted.MirSemantics.CoreContracts
import CoreContractsSanity

/-!
# Leaf Guard Refutations for `Trusted.MirSemantics.CoreContracts`

Direct-call negative refutations decoupled from `Boundary.lean` and
`GuardRefuteBase.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Guard `core_contracts_slice_subslice_in_mut`: `Index::index(0..1)` on a
`&mut [u8]` input over a `.shared` allocation faults with `.undefined` even
though `reqMut = .shared`, because `execSliceSubsliceOutcome` validates the
input at `inMut`. -/
theorem refute_core_contracts_slice_subslice_in_mut :
    (match execCoreContractOp sharedInit2Mem
        (.sliceIndexRange .shared (.int .i8 false))
        [(.ref .mut (.slice (.int .i8 false)), .slicePtr ⟨some 1, 0, .isize⟩ 2),
          (.range (.int .isize false), .range 0 1)]
        (.ref .shared (.slice (.int .i8 false))) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `core_contracts_slice_split_at_in_mut`: `slice::split_at(1)` on a
`&mut [u8]` input over a `.shared` allocation faults with `.undefined` even
though `reqMut = .shared`, because `execSliceSplitAtOutcome` validates the
input at `inMut`. -/
theorem refute_core_contracts_slice_split_at_in_mut :
    (match execCoreContractOp sharedInit2Mem
        (.sliceSplitAt .shared (.int .i8 false))
        [(.ref .mut (.slice (.int .i8 false)), .slicePtr ⟨some 1, 0, .isize⟩ 2),
          (.int .isize false, .scalar ⟨.isize, false, 1⟩)]
        (.tuple [.ref .shared (.slice (.int .i8 false)),
          .ref .shared (.slice (.int .i8 false))]) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `core_contracts_i128_host_overflow`: 128-bit checked, saturating,
and overflowing arithmetic detect mathematical overflow (`intHostOverflow`)
before `BitVec 128` carrier truncation across unsigned and signed edges. -/
theorem refute_core_contracts_i128_host_overflow :
    let u128Ty : MirTy := .int .i128 false
    let i128Ty : MirTy := .int .i128 true
    let u128Max : ScalarVal :=
      ⟨.i128, false, BitVec.ofNat 128 340282366920938463463374607431768211455⟩
    let u128Zero : ScalarVal := ⟨.i128, false, 0⟩
    let u128One : ScalarVal := ⟨.i128, false, 1⟩
    let u128Two : ScalarVal := ⟨.i128, false, 2⟩
    let i128Max : ScalarVal :=
      ⟨.i128, true, BitVec.ofNat 128 170141183460469231731687303715884105727⟩
    let i128Min : ScalarVal :=
      ⟨.i128, true, BitVec.ofNat 128 170141183460469231731687303715884105728⟩
    let i128One : ScalarVal := ⟨.i128, true, 1⟩
    let i128NegOne : ScalarVal :=
      ⟨.i128, true, BitVec.ofNat 128 340282366920938463463374607431768211455⟩
    let u128Two64 : ScalarVal :=
      ⟨.i128, false, BitVec.ofNat 128 18446744073709551616⟩
    execCoreContractOp MemoryState.empty (.numCheckedAdd .i128 false)
      [(u128Ty, .scalar u128Max), (u128Ty, .scalar u128One)]
      (.option u128Ty) =
      .ok (.optionVal none, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numCheckedSub .i128 false)
      [(u128Ty, .scalar u128Zero), (u128Ty, .scalar u128One)]
      (.option u128Ty) =
      .ok (.optionVal none, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numCheckedAdd .i128 true)
      [(i128Ty, .scalar i128Max), (i128Ty, .scalar i128One)]
      (.option i128Ty) =
      .ok (.optionVal none, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numCheckedMul .i128 false)
      [(u128Ty, .scalar u128Max), (u128Ty, .scalar u128Two)]
      (.option u128Ty) =
      .ok (.optionVal none, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numSaturatingAdd .i128 false)
      [(u128Ty, .scalar u128Max), (u128Ty, .scalar u128One)] u128Ty =
      .ok (.scalar u128Max, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numSaturatingAdd .i128 true)
      [(i128Ty, .scalar i128Max), (i128Ty, .scalar i128One)] i128Ty =
      .ok (.scalar i128Max, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numSaturatingAdd .i128 true)
      [(i128Ty, .scalar i128Min), (i128Ty, .scalar i128NegOne)] i128Ty =
      .ok (.scalar i128Min, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numOverflowingAdd .i128 false)
      [(u128Ty, .scalar u128Max), (u128Ty, .scalar u128One)]
      (.tuple [u128Ty, .bool]) =
      .ok (.tuple [.scalar u128Zero, .bool true], MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numOverflowingSub .i128 false)
      [(u128Ty, .scalar u128Zero), (u128Ty, .scalar u128One)]
      (.tuple [u128Ty, .bool]) =
      .ok (.tuple [.scalar u128Max, .bool true], MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numOverflowingAdd .i128 true)
      [(i128Ty, .scalar i128Max), (i128Ty, .scalar i128One)]
      (.tuple [i128Ty, .bool]) =
      .ok (.tuple [.scalar i128Min, .bool true], MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numOverflowingMul .i128 false)
      [(u128Ty, .scalar u128Two64), (u128Ty, .scalar u128Two64)]
      (.tuple [u128Ty, .bool]) =
      .ok (.tuple [.scalar u128Zero, .bool true], MemoryState.empty) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `core_contracts_option_unwrap_refs_valid`: `Option::unwrap` on
`Some(&u8)` pointing into a dead allocation faults `.undefined` via
`refsValidInMem`, while a live `Some(&u8)` succeeds. -/
theorem refute_core_contracts_option_unwrap_refs_valid :
    let refU8Ty : MirTy := .ref .shared (.int .i8 false)
    let deadMem : MemoryState := {
      allocations := [{
        allocId := 2
        alignLog2 := 0
        mutability := .shared
        bytes := [.init 7 none]
        live := false
      }]
      nextAllocId := 3
    }
    let liveMem : MemoryState := {
      allocations := [{
        allocId := 2
        alignLog2 := 0
        mutability := .shared
        bytes := [.init 7 none]
        live := true
      }]
      nextAllocId := 3
    }
    execCoreContractOp deadMem (.optionUnwrap refU8Ty)
      [(.option refU8Ty, .optionVal (some (.ptr ⟨some 2, 0, .isize⟩)))]
      refU8Ty = .error .undefined ∧
    execCoreContractOp liveMem (.optionUnwrap refU8Ty)
      [(.option refU8Ty, .optionVal (some (.ptr ⟨some 2, 0, .isize⟩)))]
      refU8Ty = .ok (.ptr ⟨some 2, 0, .isize⟩, liveMem) :=
  ⟨rfl, rfl⟩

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

/-- Guard `core_contracts_default_val_dst_type`: `CoreCallOp.defaultVal`
rejects a destination type that disagrees with the op's integer type. -/
theorem refute_core_contracts_default_val_dst_type :
    (match execCoreContractOp nestedU32Mem (.defaultVal (.int .i8 false)) []
        (.int .i32 false) with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `core_contracts_ref_int_partial_eq_second_arg`:
`CoreCallOp.refIntPartialEq` validates and reads the second `&&int` argument,
faulting `.undefined` when the second argument's inner `&u32` is dead. -/
theorem refute_core_contracts_ref_int_partial_eq_second_arg :
    let rrU32 := MirTy.ref .shared (.ref .shared (.int .i32 false))
    (match execCoreContractOp nestedU32Mem (.refIntPartialEq .i32 false false)
        [(rrU32, .ptr ⟨some 2, 0, .isize⟩), (rrU32, .ptr ⟨some 3, 0, .isize⟩)]
        .bool with
     | .error .undefined => True
     | _ => False) ∧
    (match execCoreContractOp nestedU32Mem (.refIntPartialEq .i32 false false)
        [(rrU32, .ptr ⟨some 2, 0, .isize⟩), (rrU32, .ptr ⟨some 2, 0, .isize⟩)]
        .bool with
     | .ok (.bool true, _) => True
     | _ => False) :=
  ⟨trivial, trivial⟩

/-- Guard `core_contracts_ref_int_ord_cmp_second_arg`:
`CoreCallOp.refIntOrdCmp` validates and reads the second `&int` argument,
faulting `.undefined` when the second argument's `&i32` is dead while
returning `.ordering .equal` on two valid equal `&i32` references. -/
theorem refute_core_contracts_ref_int_ord_cmp_second_arg :
    let rI32 := MirTy.ref .shared (.int .i32 true)
    let m : MemoryState :=
      { allocations := [
          { allocId := 1, alignLog2 := 2, mutability := .shared,
            bytes := [.init 5 none, .init 0 none, .init 0 none, .init 0 none],
            live := true },
          { allocId := 2, alignLog2 := 2, mutability := .shared,
            bytes := [.init 5 none, .init 0 none, .init 0 none, .init 0 none],
            live := false }
        ], nextAllocId := 3 }
    (match execCoreContractOp m (.refIntOrdCmp .i32 true)
        [(rI32, .ptr ⟨some 1, 0, .isize⟩), (rI32, .ptr ⟨some 2, 0, .isize⟩)]
        .ordering with
     | .error .undefined => True
     | _ => False) ∧
    (match execCoreContractOp m (.refIntOrdCmp .i32 true)
        [(rI32, .ptr ⟨some 1, 0, .isize⟩), (rI32, .ptr ⟨some 1, 0, .isize⟩)]
        .ordering with
     | .ok (.ordering .equal, _) => True
     | _ => False) :=
  ⟨trivial, trivial⟩

/-- Guard `core_contracts_ref_int_ord_cmp_ty_match`:
`CoreCallOp.refIntOrdCmp` fails closed with `.error .unsupported` when
the argument integer width, signedness, or destination type disagrees with
the operation's parameters. -/
theorem refute_core_contracts_ref_int_ord_cmp_ty_match :
    let m : MemoryState :=
      { allocations := [{
          allocId := 1, alignLog2 := 2, mutability := .shared,
          bytes := [.init 5 none, .init 0 none, .init 0 none, .init 0 none],
          live := true }],
        nextAllocId := 2 }
    execCoreContractOp m (.refIntOrdCmp .i32 true)
      [(.ref .shared (.int .i32 true), .ptr ⟨some 1, 0, .isize⟩),
       (.ref .shared (.int .i32 true), .ptr ⟨some 1, 0, .isize⟩)]
      .bool = .error .unsupported ∧
    execCoreContractOp m (.refIntOrdCmp .i32 true)
      [(.ref .shared (.int .i32 false), .ptr ⟨some 1, 0, .isize⟩),
       (.ref .shared (.int .i32 true), .ptr ⟨some 1, 0, .isize⟩)]
      .ordering = .error .unsupported ∧
    execCoreContractOp m (.refIntOrdCmp .i32 true)
      [(.ref .shared (.int .i16 true), .ptr ⟨some 1, 0, .isize⟩),
       (.ref .shared (.int .i32 true), .ptr ⟨some 1, 0, .isize⟩)]
      .ordering = .error .unsupported :=
  ⟨rfl, rfl, rfl⟩



/-- Guard `core_contracts_next_power_of_two_overflow_trap`: `next_power_of_two`
fails closed via `corePanicTrap` when `self > 2^(BITS - 1)`. -/
theorem refute_core_contracts_next_power_of_two_overflow_trap :
    execNextPowerOfTwo .i8 129 = .error corePanicTrap :=
  rfl

/-- Guard `core_contracts_next_multiple_of_div_zero_trap`: `next_multiple_of`
fails closed via `corePanicTrap` when `rhs = 0`. -/
theorem refute_core_contracts_next_multiple_of_div_zero_trap :
    execNextMultipleOf .i8 0 0 = .error corePanicTrap :=
  rfl

/-- Guard `core_contracts_next_multiple_of_overflow_trap`: `next_multiple_of`
fails closed via `corePanicTrap` when the rounded result exceeds `2^BITS - 1`.
-/
theorem refute_core_contracts_next_multiple_of_overflow_trap :
    execNextMultipleOf .i8 255 2 = .error corePanicTrap :=
  rfl

/-- Guard `core_contracts_next_power_of_two_unsigned_only`: signed
`numNextPowerOfTwo` calls fail closed as `.unsupported`. -/
theorem refute_core_contracts_next_power_of_two_unsigned_only :
    execCoreContractOp MemoryState.empty (.numNextPowerOfTwo .i8 true)
      [(.int .i8 true, .scalar ⟨.i8, true, 4⟩)] (.int .i8 false) =
      .error .unsupported :=
  rfl

/-- Guard `core_contracts_next_multiple_of_unsigned_only`: signed
`numNextMultipleOf` calls fail closed as `.unsupported`. -/
theorem refute_core_contracts_next_multiple_of_unsigned_only :
    execCoreContractOp MemoryState.empty (.numNextMultipleOf .i8 true)
      [(.int .i8 true, .scalar ⟨.i8, true, 4⟩),
       (.int .i8 true, .scalar ⟨.i8, true, 2⟩)] (.int .i8 false) =
      .error .unsupported :=
  rfl

/-- Guard `core_contracts_cmp_min_tie_break`: `Ord::min` returns the first
argument (`self`) when `self` and `other` compare equal. -/
theorem refute_core_contracts_cmp_min_tie_break :
    let lU8 : ScalarVal := ⟨.i8, false, BitVec.ofNat 128 5⟩
    let rU8 : ScalarVal := ⟨.i8, false, BitVec.ofNat 128 261⟩
    execCoreContractOp MemoryState.empty (.cmpMin .i8 false)
      [(.int .i8 false, .scalar lU8), (.int .i8 false, .scalar rU8)]
      (.int .i8 false) =
      .ok (.scalar lU8, MemoryState.empty) :=
  rfl

/-- Guard `core_contracts_cmp_max_tie_break`: `Ord::max` returns the second
argument (`other`) when `self` and `other` compare equal. -/
theorem refute_core_contracts_cmp_max_tie_break :
    let lU8 : ScalarVal := ⟨.i8, false, BitVec.ofNat 128 5⟩
    let rU8 : ScalarVal := ⟨.i8, false, BitVec.ofNat 128 261⟩
    execCoreContractOp MemoryState.empty (.cmpMax .i8 false)
      [(.int .i8 false, .scalar lU8), (.int .i8 false, .scalar rU8)]
      (.int .i8 false) =
      .ok (.scalar rU8, MemoryState.empty) :=
  rfl

/-- Guard `core_contracts_div_ceil_div_zero_trap`: `div_ceil` fails closed via
`corePanicTrap` when `rhs = 0`. -/
theorem refute_core_contracts_div_ceil_div_zero_trap :
    execCoreContractOp MemoryState.empty (.numDivCeil .i8 false)
      [(.int .i8 false, .scalar ⟨.i8, false, 5⟩),
       (.int .i8 false, .scalar ⟨.i8, false, 0⟩)] (.int .i8 false) =
      .error corePanicTrap :=
  rfl

/-- Guard `core_contracts_div_ceil_unsigned_only`: signed `numDivCeil` calls
fail closed as `.unsupported`. -/
theorem refute_core_contracts_div_ceil_unsigned_only :
    execCoreContractOp MemoryState.empty (.numDivCeil .i8 true)
      [(.int .i8 true, .scalar ⟨.i8, true, 5⟩),
       (.int .i8 true, .scalar ⟨.i8, true, 2⟩)] (.int .i8 false) =
      .error .unsupported :=
  rfl

/-- Unsigned midpoint keeps the carry from bit 127 before division. -/
theorem refute_core_contracts_midpoint_wide :
    execCoreContractOp MemoryState.empty (.numMidpoint .i128 false)
      [(.int .i128 false, .scalar ⟨.i128, false, 340282366920938463463374607431768211455⟩),
       (.int .i128 false, .scalar ⟨.i128, false, 340282366920938463463374607431768211454⟩)]
      (.int .i128 false) =
      .ok (.scalar ⟨.i128, false, 340282366920938463463374607431768211454⟩,
        MemoryState.empty) :=
  rfl

/-- Unsigned midpoint rejects a signed operation on unsigned operands. -/
theorem refute_core_contracts_midpoint_unsigned :
    execCoreContractOp MemoryState.empty (.numMidpoint .i8 true)
      [(.int .i8 false, .scalar ⟨.i8, false, 5⟩),
       (.int .i8 false, .scalar ⟨.i8, false, 2⟩)] (.int .i8 false) =
      .error .unsupported :=
  rfl

/-- Unsigned midpoint rejects mismatched scalar widths. -/
theorem refute_core_contracts_midpoint_width :
    execCoreContractOp MemoryState.empty (.numMidpoint .i8 false)
      [(.int .i8 false, .scalar ⟨.i8, false, 5⟩),
       (.int .i8 false, .scalar ⟨.i16, false, 2⟩)] (.int .i8 false) =
      .error .unsupported :=
  rfl

/-- Guard `core_contracts_checked_shl_oob_none`: `checked_shl` returns `None`
when the shift amount reaches or exceeds `BITS`. -/
theorem refute_core_contracts_checked_shl_oob_none :
    execCoreContractOp MemoryState.empty (.numCheckedShl .i8 false)
      [(.int .i8 false, .scalar ⟨.i8, false, 1⟩),
       (.int .i32 false, .scalar ⟨.i32, false, 8⟩)]
      (.option (.int .i8 false)) =
      .ok (.optionVal none, MemoryState.empty) :=
  rfl

/-- Guards `core_contracts_leading_zeros_bit_test` and
`core_contracts_leading_zeros_width`: dedicated `u32::leading_zeros` and
`u64::leading_zeros` checks across zero, low-bit, and MSB-set inputs. -/
theorem refute_core_contracts_leading_zeros_u32_u64 :
    let u32Ty : MirTy := .int .i32 false
    let u64Ty : MirTy := .int .i64 false
    execCoreContractOp MemoryState.empty (.numLeadingZeros .i32 false)
      [(u32Ty, .scalar ⟨.i32, false, 0⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 32⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numLeadingZeros .i32 false)
      [(u32Ty, .scalar ⟨.i32, false, 1⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 31⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numLeadingZeros .i32 false)
      [(u32Ty, .scalar ⟨.i32, false, BitVec.ofNat 128 0x80000000⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 0⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numLeadingZeros .i64 false)
      [(u64Ty, .scalar ⟨.i64, false, 0⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 64⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numLeadingZeros .i64 false)
      [(u64Ty, .scalar ⟨.i64, false, 1⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 63⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numLeadingZeros .i64 false)
      [(u64Ty, .scalar ⟨.i64, false, BitVec.ofNat 128 0x8000000000000000⟩)]
      u32Ty =
      .ok (.scalar ⟨.i32, false, 0⟩, MemoryState.empty) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `core_contracts_count_ones_bit_count`: `count_ones` sums set bits
across `u32` and signed `i8` operands. -/
theorem refute_core_contracts_count_ones :
    let u32Ty : MirTy := .int .i32 false
    execCoreContractOp MemoryState.empty (.numCountOnes .i32 false)
      [(u32Ty, .scalar ⟨.i32, false, BitVec.ofNat 128 0x0f0f0f0f⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 16⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numCountOnes .i8 true)
      [(.int .i8 true, .scalar ⟨.i8, true, BitVec.ofNat 128 0xff⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 8⟩, MemoryState.empty) :=
  ⟨rfl, rfl⟩

/-- Guard `core_contracts_trailing_zeros_bit_test`: `trailing_zeros` stops at
the least-significant set bit for `u32` and `u64` and returns `BITS` for `0`. -/
theorem refute_core_contracts_trailing_zeros :
    let u32Ty : MirTy := .int .i32 false
    let u64Ty : MirTy := .int .i64 false
    execCoreContractOp MemoryState.empty (.numTrailingZeros .i32 false)
      [(u32Ty, .scalar ⟨.i32, false, 0⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 32⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numTrailingZeros .i32 false)
      [(u32Ty, .scalar ⟨.i32, false, 8⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 3⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numTrailingZeros .i64 false)
      [(u64Ty, .scalar ⟨.i64, false, BitVec.ofNat 128 0x100000000⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, 32⟩, MemoryState.empty) :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `core_contracts_is_multiple_of_zero_rhs`: `0.is_multiple_of(0)` is
`true` while `5.is_multiple_of(0)` is `false`. -/
theorem refute_core_contracts_is_multiple_of_zero_rhs :
    let u64Ty : MirTy := .int .i64 false
    execCoreContractOp MemoryState.empty (.numIsMultipleOf .i64 false)
      [(u64Ty, .scalar ⟨.i64, false, 0⟩), (u64Ty, .scalar ⟨.i64, false, 0⟩)]
      .bool = .ok (.bool true, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numIsMultipleOf .i64 false)
      [(u64Ty, .scalar ⟨.i64, false, 5⟩), (u64Ty, .scalar ⟨.i64, false, 0⟩)]
      .bool = .ok (.bool false, MemoryState.empty) :=
  ⟨rfl, rfl⟩

/-- Guard `core_contracts_is_multiple_of_unsigned_only`: signed
`numIsMultipleOf` fails closed as `.unsupported`. -/
theorem refute_core_contracts_is_multiple_of_unsigned_only :
    execCoreContractOp MemoryState.empty (.numIsMultipleOf .i8 true)
      [(.int .i8 true, .scalar ⟨.i8, true, 4⟩),
       (.int .i8 true, .scalar ⟨.i8, true, 2⟩)] .bool =
      .error .unsupported :=
  rfl

private noncomputable def mutInit3Mem : MemoryState :=
  { allocations := [{
      allocId := 1, alignLog2 := 0, mutability := .mut,
      bytes := [.init 10 none, .init 20 none, .init 30 none],
      live := true
    }], nextAllocId := 2 }

/-- Guard `core_contracts_split_at_mut_bounds_panic`: `split_at_mut` with
`mid > len` returns `.panicked` (which aborts under `--panic abort`). -/
theorem refute_core_contracts_split_at_mut_bounds_panic :
    execSliceSplitAtOutcome mutInit3Mem .mut .mut (.int .i8 false)
      ⟨some 1, 0, .isize⟩ 3 4 = .panicked :=
  rfl

/-- Guard `core_contracts_split_at_mut_no_shared_upgrade`: `split_at_mut`
forbids upgrading a `.shared` input slice reference to `.mut`. -/
theorem refute_core_contracts_split_at_mut_no_shared_upgrade :
    execSliceSplitAtOutcome mutInit3Mem .mut .shared (.int .i8 false)
      ⟨some 1, 0, .isize⟩ 3 1 = .fault .undefined :=
  rfl

/-- Guard `core_contracts_split_at_mut_suffix_offset_disjoint`: `split_at_mut`
advances the suffix pointer by `mid * size` so both returned `&mut` slices have
disjoint spans. -/
theorem refute_core_contracts_split_at_mut_suffix_offset_disjoint :
    let pairTy : MirTy := .tuple [
      .ref .mut (.slice (.int .i8 false)),
      .ref .mut (.slice (.int .i8 false))
    ]
    match execSliceSplitAtOutcome mutInit3Mem .mut .mut (.int .i8 false)
        ⟨some 1, 0, .isize⟩ 3 1 with
    | .ok v _ => spansPairwiseDisjoint (refAccessSpans pairTy v) = true
    | _ => False :=
  rfl

/-- Guard `core_contracts_split_at_mut_suffix_len_union`: `split_at_mut` sets
the suffix slice length to `len - mid` so prefix and suffix partition the input
span without exceeding allocation bounds. -/
theorem refute_core_contracts_split_at_mut_suffix_len_union :
    execSliceSplitAtOutcome mutInit3Mem .mut .mut (.int .i8 false)
      ⟨some 1, 0, .isize⟩ 3 1 =
      .ok (.tuple [
        .slicePtr ⟨some 1, 0, .isize⟩ 1,
        .slicePtr ⟨some 1, 1, .isize⟩ 2
      ]) mutInit3Mem :=
  rfl

/-- Guard `core_contracts_array_subslice_len_u64_bound`:
`execArraySubsliceOutcome` rejects synthetic array lengths `>= 2^64` as
`.unsupported` before entering `execSliceSubsliceOutcome` (which would fault
`.undefined` on a null pointer). -/
theorem refute_core_contracts_array_subslice_len_u64_bound :
    execArraySubsliceOutcome mutInit3Mem .shared .shared .unit (Nat.pow 2 64)
      ⟨none, 0, .isize⟩ 0 0 = .fault .unsupported :=
  rfl

/-- Guard `core_contracts_subslice_oob_panics`: `&s[1..4]` on a 3-element
`&mut [u8]` panics rather than faulting. -/
theorem refute_core_contracts_subslice_oob_panics :
    execSliceSubsliceOutcome mutInit3Mem .mut .mut (.int .i8 false)
      ⟨some 1, 0, .isize⟩ 3 1 4 = .panicked :=
  rfl

/-- Guard `core_contracts_split_at_oob_panics`: `split_at(4)` on a 3-element
`&[u8]` panics (`mid > len`) rather than faulting. -/
theorem refute_core_contracts_split_at_oob_panics :
    (match execSliceSplitAtOutcome mutInit3Mem .shared .shared (.int .i8 false)
        ⟨some 1, 0, .isize⟩ 3 4 with
     | .fault _ => false
     | _ => true) = true :=
  rfl

/-- Guard `core_contracts_option_unwrap_none_panics`: `Option::<u8>::unwrap`
on `None` panics rather than faulting. -/
theorem refute_core_contracts_option_unwrap_none_panics :
    (match execCoreContractOpOutcome MemoryState.empty
        (.optionUnwrap (.int .i8 false))
        [(.option (.int .i8 false), .optionVal none)] (.int .i8 false) with
     | .panicked => true
     | _ => false) = true :=
  rfl

/-- Guard `ref_holders_option_load`: `Option::is_some` reads an `Option<&bool>`,
but no `Option<Box<bool>>`, for which `loadOptionRefV2` has no rule. The bytes
are `None` in both. -/
theorem refute_option_ref_load :
    let load (inner : MirTy) :=
      loadOptionRefV2
        { allocations := [{
            allocId := 1, alignLog2 := 3, mutability := .mut
            bytes := List.replicate 8 (.init 0 none) }]
          nextAllocId := 2 }
        .shared inner ⟨some 1, 0, .isize⟩
    load (.ref .shared .bool) = .ok none ∧
    load (.box .bool) = .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `core_contracts_mem_replace_readonly_zst`: `execMemReplace` on a
zero-sized `()` pointee in a live `.shared` `.rodata` allocation succeeds
(`lay.size == 0`) rather than faulting on `.shared`. -/
theorem refute_core_contracts_mem_replace_readonly_zst :
    let m : MemoryState := {
      allocations := [{
        allocId := 1, alignLog2 := 0, mutability := .shared,
        bytes := [], live := true
      }]
      nextAllocId := 2
    }
    execMemReplace m .unit ⟨some 1, 0, .isize⟩ .unit = .ok (.unit, m) :=
  rfl


/-- Guard `core_contracts_unit_partial_eq_validates_refs`:
`CoreCallOp.unitPartialEq` validates both `&()` references via `refValidInMem`,
faulting `.undefined` on a null `&()` pointer. -/
theorem refute_core_contracts_unit_partial_eq_validates_refs :
    (match execCoreContractOp nestedU32Mem (.unitPartialEq false)
        [(.ref .shared .unit, .ptr ⟨none, 0, .isize⟩),
         (.ref .shared .unit, .ptr ⟨none, 1, .isize⟩)]
        .bool with
     | .error .undefined => True
     | _ => False) ∧
    (match execCoreContractOp nestedU32Mem (.unitPartialEq false)
        [(.ref .shared .unit, .ptr ⟨none, 1, .isize⟩),
         (.ref .shared .unit, .ptr ⟨none, 1, .isize⟩)]
        .bool with
     | .ok (.bool true, _) => True
     | _ => False) :=
  ⟨trivial, trivial⟩

private noncomputable def u8Ty : MirTy := .int .i8 false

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

/-- `Option<E>` as a payload enum: `None` is the niche `3` of `E`'s tag. -/
noncomputable def seOptTy : MirTy :=
  .adtEnum ⟨2, 8, 2, .isize, true, [0, 1], 0, .i16, false, 0, 3,
    .niche 1 0 0 3⟩
    [.struct_ ⟨21, 8, 2, []⟩ [], .struct_ ⟨22, 8, 2, [0]⟩ [seETy]]

/-- The live allocation `aid`, aligned to `2^align`, holding `v : ty`. -/
private noncomputable def dcAlloc (aid : AllocId) (align : Nat) (ty : MirTy)
    (v : Val) : Allocation := {
  allocId := aid
  alignLog2 := align
  mutability := .mut
  bytes :=
    match encodeValV2 profileV2TargetEndian ty v with
    | .ok bs => bs
    | .error _ => []
}

/-- Allocation 1 holds `Some(E::B(4))` and allocation 2 holds `None`. -/
noncomputable def seOptMem : MemoryState := {
  allocations := [
    dcAlloc 1 2 seOptTy (.adtVal 1 (.tuple [.adtVal 1 (.tuple [seU16 4])])),
    dcAlloc 2 2 seOptTy (.adtVal 0 (.tuple []))]
  nextAllocId := 3
}

/-- Guard `core_adt_option_shape`: `Option::is_none` on an `Option` that is a
payload enum reads its variant, and the payload enum must have the shape of
`Option<inner>`. -/
theorem refute_core_adt_option_shape :
    execCoreContractOp seOptMem (.optionIsNone seETy)
        [(.ref .shared seOptTy, .ptr ⟨some 1, 0, .isize⟩)] .bool =
      .ok (.bool false, seOptMem) ∧
    execCoreContractOp seOptMem (.optionIsNone seETy)
        [(.ref .shared seOptTy, .ptr ⟨some 2, 0, .isize⟩)] .bool =
      .ok (.bool true, seOptMem) ∧
    execCoreContractOp seOptMem (.optionIsSome seETy)
        [(.ref .shared seOptTy, .ptr ⟨some 2, 0, .isize⟩)] .bool =
      .ok (.bool false, seOptMem) ∧
    execCoreContractOp seOptMem (.optionIsNone (.int .i32 false))
        [(.ref .shared seOptTy, .ptr ⟨some 1, 0, .isize⟩)] .bool =
      .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A `u8` value. -/
noncomputable def tryU8 (n : Nat) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩

/-- `Result<u8, err>`, `[Ok(u8), Err(err)]`. The contracts below read only
the variant shapes, not the layout. -/
noncomputable def tryResTy (ok err : MirTy) : MirTy :=
  .adtEnum ⟨70, 2, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨71, 2, 0, [1]⟩ [ok], .struct_ ⟨72, 2, 0, [1]⟩ [err]]

/-- `?`'s residual `Result<Infallible, err>`, `Variants::Single { index: 1 }`.
-/
noncomputable def tryResidualTy (err : MirTy) : MirTy :=
  .adtEnum ⟨73, 1, 0, .isize, true, [0, 1], 0, .i8, false, 1, 1, .single⟩
    [.struct_ ⟨74, 0, 0, [0]⟩ [.never], .struct_ ⟨75, 1, 0, [0]⟩ [err]]

/-- `ControlFlow<b, cont>`, `[Continue(cont), Break(b)]`. -/
noncomputable def tryCfTy (cont b : MirTy) : MirTy :=
  .adtEnum ⟨76, 2, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨77, 2, 0, [1]⟩ [cont], .struct_ ⟨78, 2, 0, [1]⟩ [b]]

/-- `Option<inner>` as a payload enum, `[None, Some(inner)]`. -/
noncomputable def tryOptTy (inner : MirTy) : MirTy :=
  .adtEnum ⟨79, 2, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨80, 2, 0, []⟩ [], .struct_ ⟨81, 2, 0, [1]⟩ [inner]]

/-- `?`'s residual `Option<Infallible>`, `Variants::Single { index: 0 }`. -/
noncomputable def tryOptResidualTy : MirTy :=
  .adtEnum ⟨82, 0, 0, .isize, true, [0, 1], 0, .i8, false, 0, 0, .single⟩
    [.struct_ ⟨83, 0, 0, []⟩ [], .struct_ ⟨84, 0, 0, [0]⟩ [.never]]

/-- `u8`, `u16`, and the `ControlFlow` that `Result<u8, u8>::branch` returns.
-/
noncomputable def tryU8Ty : MirTy := .int .i8 false

noncomputable def tryU16Ty : MirTy := .int .i16 false

noncomputable def tryResCfTy : MirTy :=
  tryCfTy tryU8Ty (tryResidualTy tryU8Ty)

/-- Guards `core_try_branch_result_*`, `core_adt_result_shape_{ok,err}`, and
`core_adt_control_flow_{continue,break}`: `Result<u8, u8>::branch` maps
`Ok(4)` to `Continue(4)` and `Err(5)` to `Break(Err(5))`, while another
source `Result` or a destination other than
`ControlFlow<Result<Infallible, u8>, u8>` is unsupported. -/
theorem refute_core_try_branch_result :
    execCoreContractOp MemoryState.empty (.tryBranchResult tryU8Ty tryU8Ty)
        [(tryResTy tryU8Ty tryU8Ty, .adtVal 0 (.tuple [tryU8 4]))]
        tryResCfTy =
      .ok (.adtVal 0 (.tuple [tryU8 4]), MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.tryBranchResult tryU8Ty tryU8Ty)
        [(tryResTy tryU8Ty tryU8Ty, .adtVal 1 (.tuple [tryU8 5]))]
        tryResCfTy =
      .ok (.adtVal 1 (.tuple [.adtVal 1 (.tuple [tryU8 5])]),
        MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.tryBranchResult tryU8Ty tryU8Ty)
        [(tryResTy tryU16Ty tryU8Ty, .adtVal 1 (.tuple [tryU8 5]))]
        tryResCfTy = .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.tryBranchResult tryU8Ty tryU8Ty)
        [(tryResTy tryU8Ty tryU16Ty, .adtVal 1 (.tuple [tryU8 5]))]
        tryResCfTy = .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.tryBranchResult tryU8Ty tryU8Ty)
        [(tryResTy tryU8Ty tryU8Ty, .adtVal 1 (.tuple [tryU8 5]))]
        (tryCfTy tryU8Ty (tryResidualTy tryU16Ty)) = .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.tryBranchResult tryU8Ty tryU8Ty)
        [(tryResTy tryU8Ty tryU8Ty, .adtVal 1 (.tuple [tryU8 5]))]
        (tryCfTy tryU8Ty (tryResTy tryU8Ty tryU8Ty)) = .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.tryBranchResult tryU8Ty tryU8Ty)
        [(tryResTy tryU8Ty tryU8Ty, .adtVal 1 (.tuple [tryU8 5]))]
        (tryCfTy tryU16Ty (tryResidualTy tryU8Ty)) = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `core_try_branch_option_*` and `core_adt_option_residual`:
`Option<u8>::branch`, on an `Option` or a payload-enum `Option`, maps
`Some(4)` to `Continue(4)` and `None` to `Break(None)`, while another source
`Option` or a destination other than `ControlFlow<Option<Infallible>, u8>` is
unsupported. -/
theorem refute_core_try_branch_option :
    execCoreContractOp MemoryState.empty (.tryBranchOption tryU8Ty)
        [(.option tryU8Ty, .optionVal (some (tryU8 4)))]
        (tryCfTy tryU8Ty tryOptResidualTy) =
      .ok (.adtVal 0 (.tuple [tryU8 4]), MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryU8Ty)
        [(.option tryU8Ty, .optionVal none)]
        (tryCfTy tryU8Ty tryOptResidualTy) =
      .ok (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]), MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryU8Ty)
        [(.option tryU16Ty, .optionVal none)]
        (tryCfTy tryU8Ty tryOptResidualTy) = .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryU8Ty)
        [(.option tryU8Ty, .optionVal none)]
        (tryCfTy tryU8Ty (tryResidualTy tryU8Ty)) = .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryU8Ty)
        [(.option tryU8Ty, .optionVal none)]
        (tryCfTy tryU8Ty (tryOptTy tryU8Ty)) = .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryU8Ty)
        [(tryOptTy tryU8Ty, .adtVal 1 (.tuple [tryU8 4]))]
        (tryCfTy tryU8Ty tryOptResidualTy) =
      .ok (.adtVal 0 (.tuple [tryU8 4]), MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryU8Ty)
        [(tryOptTy tryU8Ty, .adtVal 0 (.tuple []))]
        (tryCfTy tryU8Ty tryOptResidualTy) =
      .ok (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]), MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryU8Ty)
        [(tryOptTy tryU16Ty, .adtVal 0 (.tuple []))]
        (tryCfTy tryU8Ty tryOptResidualTy) = .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryU8Ty)
        [(tryOptTy tryU8Ty, .adtVal 0 (.tuple []))]
        (tryCfTy tryU16Ty tryOptResidualTy) = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `core_from_residual_result_*`: `Result<u8, u8>::from_residual`
maps the residual `Err(5)` to `Err(5)` only when the residual's and the
destination's error types are both `u8`, so that `From` is the identity. -/
theorem refute_core_from_residual_result :
    execCoreContractOp MemoryState.empty
        (.fromResidualResult tryU8Ty tryU8Ty)
        [(tryResidualTy tryU8Ty, .adtVal 1 (.tuple [tryU8 5]))]
        (tryResTy tryU8Ty tryU8Ty) =
      .ok (.adtVal 1 (.tuple [tryU8 5]), MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty
        (.fromResidualResult tryU8Ty tryU8Ty)
        [(tryResidualTy tryU16Ty, .adtVal 1 (.tuple [tryU8 5]))]
        (tryResTy tryU8Ty tryU8Ty) = .error .unsupported ∧
    execCoreContractOp MemoryState.empty
        (.fromResidualResult tryU8Ty tryU8Ty)
        [(tryResidualTy tryU8Ty, .adtVal 1 (.tuple [tryU8 5]))]
        (tryResTy tryU8Ty tryU16Ty) = .error .unsupported :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `core_from_residual_option_*`: `Option<u8>::from_residual` maps
the residual `None` to `None`, as an `Option` or a payload-enum `Option`,
while another residual or destination is unsupported. -/
theorem refute_core_from_residual_option :
    execCoreContractOp MemoryState.empty (.fromResidualOption tryU8Ty)
        [(tryOptResidualTy, .adtVal 0 (.tuple []))] (.option tryU8Ty) =
      .ok (.optionVal none, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.fromResidualOption tryU8Ty)
        [(tryOptResidualTy, .adtVal 0 (.tuple []))] (tryOptTy tryU8Ty) =
      .ok (.adtVal 0 (.tuple []), MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.fromResidualOption tryU8Ty)
        [(tryOptTy tryU8Ty, .adtVal 0 (.tuple []))] (.option tryU8Ty) =
      .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.fromResidualOption tryU8Ty)
        [(tryOptResidualTy, .adtVal 0 (.tuple []))] (.option tryU16Ty) =
      .error .unsupported ∧
    execCoreContractOp MemoryState.empty (.fromResidualOption tryU8Ty)
        [(tryOptResidualTy, .adtVal 0 (.tuple []))] (tryOptTy tryU16Ty) =
      .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Shared `&u8` type and dangling pointer for `?` call-boundary validity
refutations. -/
noncomputable def tryRefU8Ty : MirTy := .ref .shared tryU8Ty

noncomputable def tryDanglingPtr : Val := .ptr ⟨some 9, 0, .isize⟩

/-- A live 1-byte heap allocation for aliasing `Box<u8>` pair refutations. -/
noncomputable def tryBoxPairTy : MirTy := .tuple [.box tryU8Ty, .box tryU8Ty]

noncomputable def tryAliasedBoxPair : Val :=
  .tuple [.boxPtr ⟨some 1, 0, .isize⟩ none, .boxPtr ⟨some 1, 0, .isize⟩ none]

noncomputable def tryOneByteMem : MemoryState :=
  { nextAllocId := 2
    allocations := [{ allocId := 1, alignLog2 := 0, mutability := .mut,
                      bytes := [.init 7 none], live := true }] }

/-- Guards `ref_holders_unwrap_fault`, `ref_holders_branch_fault`, and
`ref_holders_residual_fault`: a contract that passes on a `&mut &u8` whose inner
reference dangles is unsupported, because no step has used that one. -/
theorem refute_payload_refs_fault :
    let ty : MirTy := .ref .mut tryRefU8Ty
    let mem : MemoryState := {
      allocations := [{
        allocId := 1, alignLog2 := 3, mutability := .mut
        bytes := List.replicate 8 (.init 0 (some 9)) }]
      nextAllocId := 2 }
    let run (op : CoreCallOp) (argTy : MirTy) (arg : Val) (dstTy : MirTy) :=
      execCoreContractOp mem op [(argTy, arg)] dstTy
    let v : Val := .ptr ⟨some 1, 0, .isize⟩
    let some : Val := .adtVal 1 (.tuple [v])
    run (.optionUnwrap ty) (.option ty) (.optionVal (.some v)) ty =
      .error .unsupported ∧
    run (.tryBranchOption ty) (.option ty) (.optionVal (.some v))
      (tryCfTy ty tryOptResidualTy) = .error .unsupported ∧
    run (.tryBranchOption ty) (tryOptTy ty) some
      (tryCfTy ty tryOptResidualTy) = .error .unsupported ∧
    run (.tryBranchResult ty ty) (tryResTy ty ty) (.adtVal 0 (.tuple [v]))
      (tryCfTy ty (tryResidualTy ty)) = .error .unsupported ∧
    run (.tryBranchResult ty ty) (tryResTy ty ty) some
      (tryCfTy ty (tryResidualTy ty)) = .error .unsupported ∧
    run (.fromResidualResult ty ty) (tryResidualTy ty) some
      (tryResTy ty ty) = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `ref_holders_unwrap_shape`, `ref_holders_unwrap_dyn_shape`,
`ref_holders_unwrap_dyn_valid`, and `ref_holders_unwrap_dyn_spans`: the payload
is a pair with an `&&bool`, whose stored reference leads to slot 2. If the other
reference is a `&mut` to slot 2, there is no verdict. A payload that is wrong in
another way has undefined behavior, as before stored references were followed: a
third part that is no value of its type, a `&dyn` without a vtable of the
program, or a `&mut` to the place of a `&dyn`. -/
theorem refute_unwrap_fault :
    let flat : MirTy := .ref .shared (.ref .shared .bool)
    let dyn : MirTy := .ref .shared (.dynTrait 1)
    let at_ (aid : AllocId) : Val := .ptr ⟨some aid, 0, .isize⟩
    let obj (vtable : Nat) : Val := .dynPtr ⟨some 3, 0, .isize⟩ vtable
    let bool (aid : AllocId) : Allocation :=
      { allocId := aid, alignLog2 := 0, mutability := .mut, bytes := [.init 1] }
    let mem : MemoryState := {
      allocations := [{
        allocId := 1, alignLog2 := 3, mutability := .mut
        bytes := List.replicate 8 (.init 0 (some 2)) }, bool 2, bool 3, bool 4]
      nextAllocId := 5 }
    let unwrap (tys : List MirTy) (vs : List Val) : CoreCallOutcome :=
      let ty : MirTy := .tuple (flat :: tys)
      execCoreContractOpWithVTablesOutcome [⟨1, .bool, 1, 0, []⟩] mem
        (.optionUnwrap ty)
        [(tryOptTy ty, .adtVal 1 (.tuple [.tuple (at_ 1 :: vs)]))] ty
    let fault : CoreCallOutcome → Option FaultKind
      | .fault k => some k
      | _ => none
    fault (unwrap [.ref .mut .bool] [at_ 4]) = none ∧
    fault (unwrap [.ref .mut .bool] [at_ 2]) = some .unsupported ∧
    fault (unwrap [.ref .mut .bool, tryU8Ty] [at_ 4, .bool true]) =
      some .undefined ∧
    fault (unwrap [.ref .mut .bool, dyn] [at_ 4, obj 0]) = none ∧
    fault (unwrap [.ref .mut .bool, dyn] [at_ 2, obj 0]) = some .unsupported ∧
    fault (unwrap [.ref .mut .bool, dyn, tryU8Ty] [at_ 4, obj 0, .bool true]) =
      some .undefined ∧
    fault (unwrap [.ref .mut .bool, dyn] [at_ 4, obj 7]) = some .undefined ∧
    fault (unwrap [.ref .mut .bool, dyn] [at_ 3, obj 0]) = some .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `core_try_payload_refs_valid`, `core_try_payload_spans_disjoint`,
`core_try_branch_result_{ok,err}_valid`, `core_try_branch_option{,_adt}_valid`,
and `core_from_residual_result_valid`: by-value payloads crossing a `?`
`Try::branch` or `FromResidual::from_residual` call boundary reject dangling
references and aliasing owned handles with `.error .undefined`. -/
theorem refute_core_try_payload_valid :
    execCoreContractOp MemoryState.empty (.tryBranchResult tryRefU8Ty tryU8Ty)
        [(tryResTy tryRefU8Ty tryU8Ty, .adtVal 0 (.tuple [tryDanglingPtr]))]
        (tryCfTy tryRefU8Ty (tryResidualTy tryU8Ty)) = .error .undefined ∧
    execCoreContractOp MemoryState.empty (.tryBranchResult tryU8Ty tryRefU8Ty)
        [(tryResTy tryU8Ty tryRefU8Ty, .adtVal 1 (.tuple [tryDanglingPtr]))]
        (tryCfTy tryU8Ty (tryResidualTy tryRefU8Ty)) = .error .undefined ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryRefU8Ty)
        [(.option tryRefU8Ty, .optionVal (some tryDanglingPtr))]
        (tryCfTy tryRefU8Ty tryOptResidualTy) = .error .undefined ∧
    execCoreContractOp MemoryState.empty (.tryBranchOption tryRefU8Ty)
        [(tryOptTy tryRefU8Ty, .adtVal 1 (.tuple [tryDanglingPtr]))]
        (tryCfTy tryRefU8Ty tryOptResidualTy) = .error .undefined ∧
    execCoreContractOp MemoryState.empty (.fromResidualResult tryU8Ty tryRefU8Ty)
        [(tryResidualTy tryRefU8Ty, .adtVal 1 (.tuple [tryDanglingPtr]))]
        (tryResTy tryU8Ty tryRefU8Ty) = .error .undefined ∧
    execCoreContractOp tryOneByteMem (.tryBranchResult tryBoxPairTy tryU8Ty)
        [(tryResTy tryBoxPairTy tryU8Ty, .adtVal 0 (.tuple [tryAliasedBoxPair]))]
        (tryCfTy tryBoxPairTy (tryResidualTy tryU8Ty)) = .error .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `core_scalar_clone_prim_only`: `CoreCallOp.scalarClone` fails closed
with `.error .unsupported` on non-primitive types such as `.unit` even when
backed by a valid shared reference. -/
theorem refute_core_scalar_clone_prim_only :
    let m : MemoryState :=
      { allocations := [{
          allocId := 1
          alignLog2 := 0
          mutability := .shared
          bytes := [.init 0]
          live := true }]
      , nextAllocId := 2 }
    execCoreContractOp m (.scalarClone .unit)
      [(.ref .shared .unit, .ptr ⟨some 1, 0, .isize⟩)] .unit =
      .error .unsupported :=
  rfl

/-- Guard `core_scalar_clone_ty_match`: `CoreCallOp.scalarClone` fails closed
with `.error .unsupported` when the receiver pointee or destination type
disagrees with the operation's primitive type. -/
theorem refute_core_scalar_clone_ty_match :
    let m : MemoryState :=
      { allocations := [{
          allocId := 1
          alignLog2 := 1
          mutability := .shared
          bytes := [.init 1, .init 0]
          live := true }]
      , nextAllocId := 2 }
    execCoreContractOp m (.scalarClone (.int .i8 false))
      [(.ref .shared (.int .i16 false), .ptr ⟨some 1, 0, .isize⟩)]
      (.int .i8 false) = .error .unsupported ∧
    execCoreContractOp m (.scalarClone (.int .i8 false))
      [(.ref .shared (.int .i8 false), .ptr ⟨some 1, 0, .isize⟩)]
      (.int .i16 false) = .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `core_scalar_clone_invalid_bytes`: `CoreCallOp.scalarClone` faults
with `.error .undefined` when `loadIndirectV2` returns `.ok none` on
uninitialized bytes. -/
theorem refute_core_scalar_clone_invalid_bytes :
    let m : MemoryState :=
      { allocations := [{
          allocId := 1
          alignLog2 := 0
          mutability := .shared
          bytes := [.uninit]
          live := true }]
      , nextAllocId := 2 }
    execCoreContractOp m (.scalarClone .bool)
      [(.ref .shared .bool, .ptr ⟨some 1, 0, .isize⟩)]
      .bool = .error .undefined :=
  rfl

/-- The owned `Vec<u8>` type. -/
noncomputable def mrVecTy : MirTy := .vec u8Ty

/-- Allocation 1 holds a `Box<u8>` handle whose buffer, allocation 99, does
not exist; allocation 2 is a valid `u8` buffer. -/
noncomputable def mrDanglingBoxMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 3, mutability := .mut,
      bytes :=
        match encodeValV2 profileV2TargetEndian (.box u8Ty)
            (.boxPtr ⟨some 99, 0, .isize⟩ none) with
        | .ok bs => bs
        | .error _ => [] },
    { allocId := 2, alignLog2 := 0, mutability := .mut,
      bytes := [.init 7 none] }]
  nextAllocId := 3
}

/-- Guard `core_mem_replace_old_valid`: `mem::replace` validates `*dest`
before overwriting it, so replacing a `Box<u8>` whose buffer dangles is
`.undefined` instead of returning the dangling handle as the old value. -/
theorem refute_core_mem_replace_old_valid :
    execMemReplace mrDanglingBoxMem (.box u8Ty) ⟨some 1, 0, .isize⟩
        (.boxPtr ⟨some 2, 0, .isize⟩ none) = .error .undefined :=
  rfl

/-- Guard `core_mem_replace_ty`: `mem::replace` of a reference type is
`.unsupported` before its source is validated, so a dangling `&u8` source
does not turn the refusal into `.undefined`. -/
theorem refute_core_mem_replace_ty :
    execMemReplace MemoryState.empty (.ref .shared u8Ty) ⟨some 9, 0, .isize⟩
        (.ptr ⟨some 9, 0, .isize⟩) = .error .unsupported :=
  rfl

/-- Owned pair `(Box<u8>, Box<u8>)` layout used by
`refute_core_mem_replace_spans_disjoint`. -/
noncomputable def mrPairBoxTy : MirTy :=
  .struct_ ⟨9, 16, 3, [0, 8]⟩ [.box u8Ty, .box u8Ty]

/-- Recursive node `{ tag: u64, next: Option<Box<Self>> }` (id `7`) used to
detect `*dest` vs `src` buffer overlap in `mem::replace`. -/
noncomputable def mrRecNodeDefn : MirTy :=
  .struct_ ⟨7, 16, 3, [0, 8]⟩ [.int .i64 false, .option (.box (.recSelf 7))]

/-- Closed recursive type of `mrRecNodeDefn`. -/
noncomputable def mrRecNodeTy : MirTy := .recAdt 7 mrRecNodeDefn

/-- Allocation 1 holds a valid `(Box<u8>, Box<u8>)` owning buffers 3 and 4;
allocations 2, 3, and 4 are live mutable `u8` buffers. -/
noncomputable def mrPairDisjointMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 3, mutability := .mut,
      bytes :=
        match encodeValV2 profileV2TargetEndian mrPairBoxTy
            (.tuple [.boxPtr ⟨some 3, 0, .isize⟩ none,
              .boxPtr ⟨some 4, 0, .isize⟩ none]) with
        | .ok bs => bs
        | .error _ => [] },
    { allocId := 2, alignLog2 := 0, mutability := .mut,
      bytes := [.init 7 none] },
    { allocId := 3, alignLog2 := 0, mutability := .mut,
      bytes := [.init 8 none] },
    { allocId := 4, alignLog2 := 0, mutability := .mut,
      bytes := [.init 9 none] }]
  nextAllocId := 5
}

/-- Allocation 1 holds a leaf `mrRecNodeTy` (`next = None`). -/
noncomputable def mrRecNodeLeafMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 3, mutability := .mut,
      bytes :=
        match encodeValV2 profileV2TargetEndian mrRecNodeDefn
            (.tuple [.scalar ⟨.i64, false, 1⟩, .optionVal none]) with
        | .ok bs => bs
        | .error _ => [] }]
  nextAllocId := 2
}

/-- Allocation 1 holds `Box<u8>` pointing to live buffer 2; allocation 3 is an
independent live `u8` buffer. -/
noncomputable def mrBoxValidMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 3, mutability := .mut,
      bytes :=
        match encodeValV2 profileV2TargetEndian (.box u8Ty)
            (.boxPtr ⟨some 2, 0, .isize⟩ none) with
        | .ok bs => bs
        | .error _ => [] },
    { allocId := 2, alignLog2 := 0, mutability := .mut,
      bytes := [.init 7 none] },
    { allocId := 3, alignLog2 := 0, mutability := .mut,
      bytes := [.init 8 none] }]
  nextAllocId := 4
}

/-- Guard `core_mem_replace_spans_disjoint`: `mem::replace` faults
`.undefined` when (1) `src` has cross-field heap aliasing, (2) `*dest`
overlaps a heap buffer owned by `src` (which would form a cycle), or (3) the
old value in `*dest` shares a heap buffer with `src`; disjoint `Box<u8>`
replacement still succeeds. -/
theorem refute_core_mem_replace_spans_disjoint :
    execMemReplace mrPairDisjointMem mrPairBoxTy ⟨some 1, 0, .isize⟩
        (.tuple [.boxPtr ⟨some 2, 0, .isize⟩ none,
          .boxPtr ⟨some 2, 0, .isize⟩ none]) = .error .undefined ∧
    execMemReplace mrRecNodeLeafMem mrRecNodeTy ⟨some 1, 0, .isize⟩
        (.tuple [.scalar ⟨.i64, false, 2⟩,
          .optionVal (some (.boxPtr ⟨some 1, 0, .isize⟩ none))]) =
      .error .undefined ∧
    execMemReplace mrBoxValidMem (.box u8Ty) ⟨some 1, 0, .isize⟩
        (.boxPtr ⟨some 2, 0, .isize⟩ none) = .error .undefined ∧
    (execMemReplace mrBoxValidMem (.box u8Ty) ⟨some 1, 0, .isize⟩
        (.boxPtr ⟨some 3, 0, .isize⟩ none)).isOk = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `core_nonzero_get_checks_val`: `nonZeroGet` faults `.undefined` when
its `MirTy.nonZero` argument holds an invalid zero scalar. -/
theorem refute_core_nonzero_get_checks_val :
    execCoreContractOpInfallible MemoryState.empty (.nonZeroGet .i32 false)
        [(.nonZero .i32 false, .scalar ⟨.i32, false, BitVec.ofNat 128 0⟩)]
        (.int .i32 false) =
      .error .undefined :=
  rfl

/-- Guard `core_nonzero_new_unchecked_rejects_zero`: `nonZeroNewUnchecked`
faults `.undefined` on zero integer input. -/
theorem refute_core_nonzero_new_unchecked_rejects_zero :
    execCoreContractOpInfallible MemoryState.empty
        (.nonZeroNewUnchecked .i32 false)
        [(.int .i32 false, .scalar ⟨.i32, false, BitVec.ofNat 128 0⟩)]
        (.nonZero .i32 false) =
      .error .undefined :=
  rfl

/-- Guards `core_contract_ptr_copy_nonoverlapping_overlap`,
`core_contract_ptr_write_unaligned_mut_dst`,
`core_contract_ptr_copy_nonoverlapping_mut_dst`, and
`core_contract_ptr_copy_from_nonoverlapping_mut_dst`: overlapping same-alloc
copies fault `.undefined`, and write/copy ops reject `.shared` destinations. -/
theorem refute_core_contract_raw_ptr_guards :
    let u8Ty : MirTy := .int .i8 false
    let usizeTy : MirTy := .int .isize false
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 2, mutability := .mut,
              bytes := [.init 1, .init 2, .init 3, .init 4], live := true } ],
        nextAllocId := 2 }
    let p0 : PtrVal := ⟨some 1, 0, .isize⟩
    let p1 : PtrVal := ⟨some 1, 1, .isize⟩
    let vByte : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 9⟩
    let vCount1 : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩
    execPtrCopyNonoverlapping mem u8Ty p0 p1 2 = .error .undefined ∧
    execCoreContractOpInfallible mem (.ptrWriteUnaligned u8Ty)
      [(.rawPtr .shared u8Ty, .ptr p0), (u8Ty, vByte)] .unit =
      .error .unsupported ∧
    execCoreContractOpInfallible mem (.ptrCopyNonoverlapping .shared u8Ty)
      [(.rawPtr .shared u8Ty, .ptr p0), (.rawPtr .shared u8Ty, .ptr p1),
       (usizeTy, vCount1)] .unit = .error .unsupported ∧
    execCoreContractOpInfallible mem (.ptrCopyFromNonoverlapping u8Ty)
      [(.rawPtr .shared u8Ty, .ptr p1), (.rawPtr .shared u8Ty, .ptr p0),
       (usizeTy, vCount1)] .unit = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `core_contract_ptr_copy_nonoverlapping_prov_refused`:
`execPtrCopyNonoverlapping` fails closed with `.error .unsupported` whenever
any copied source byte carries pointer provenance. -/
theorem refute_core_contract_ptr_copy_nonoverlapping_prov_refused :
    let u8Ty : MirTy := .int .i8 false
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init 7 (some 99), .uninit], live := true } ],
        nextAllocId := 2 }
    execPtrCopyNonoverlapping mem u8Ty ⟨some 1, 0, .isize⟩
      ⟨some 1, 1, .isize⟩ 1 = .error .unsupported :=
  rfl

/-- Guards `core_contracts_num_rotate_left_mod_and_wrap` and
`core_contracts_num_rotate_right_mod_and_wrap`: `rotate_left` wraps shifted-out
high bits into the low bits and `rotate_right` wraps shifted-out low bits into
the high bits, with shift counts reduced modulo `bitWidth`. -/
theorem refute_core_contracts_num_rotate :
    let u8Ty : MirTy := .int .i8 false
    let u32Ty : MirTy := .int .i32 false
    let i16Ty : MirTy := .int .i16 true
    execCoreContractOp MemoryState.empty (.numRotateLeft .i8 false)
      [(u8Ty, .scalar ⟨.i8, false, BitVec.ofNat 128 0x81⟩),
       (u32Ty, .scalar ⟨.i32, false, BitVec.ofNat 128 9⟩)] u8Ty =
      .ok (.scalar ⟨.i8, false, BitVec.ofNat 128 0x03⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numRotateRight .i8 false)
      [(u8Ty, .scalar ⟨.i8, false, BitVec.ofNat 128 0x81⟩),
       (u32Ty, .scalar ⟨.i32, false, BitVec.ofNat 128 9⟩)] u8Ty =
      .ok (.scalar ⟨.i8, false, BitVec.ofNat 128 0xc0⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numRotateRight .i16 true)
      [(i16Ty, .scalar ⟨.i16, true, BitVec.ofNat 128 0x8001⟩),
       (u32Ty, .scalar ⟨.i32, false, BitVec.ofNat 128 1⟩)] i16Ty =
      .ok (.scalar ⟨.i16, true, BitVec.ofNat 128 0xc000⟩, MemoryState.empty) :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `core_contracts_num_saturating_sub_clamps` and
`core_contracts_num_saturating_mul_clamps`: saturating subtraction and
multiplication clamp to `[min, max]` across signed/unsigned widths including
`i128::MIN * -1`. -/
theorem refute_core_contracts_num_saturating_sub_mul :
    let u8Ty : MirTy := .int .i8 false
    let i8Ty : MirTy := .int .i8 true
    let i128Ty : MirTy := .int .i128 true
    let i128Min : ScalarVal :=
      ⟨.i128, true, BitVec.ofNat 128 170141183460469231731687303715884105728⟩
    let i128Max : ScalarVal :=
      ⟨.i128, true, BitVec.ofNat 128 170141183460469231731687303715884105727⟩
    let i128NegOne : ScalarVal :=
      ⟨.i128, true, BitVec.ofNat 128 340282366920938463463374607431768211455⟩
    execCoreContractOp MemoryState.empty (.numSaturatingSub .i8 false)
      [(u8Ty, .scalar ⟨.i8, false, BitVec.ofNat 128 0⟩),
       (u8Ty, .scalar ⟨.i8, false, BitVec.ofNat 128 1⟩)] u8Ty =
      .ok (.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numSaturatingSub .i8 true)
      [(i8Ty, .scalar ⟨.i8, true, BitVec.ofNat 128 0x80⟩),
       (i8Ty, .scalar ⟨.i8, true, BitVec.ofNat 128 1⟩)] i8Ty =
      .ok (.scalar ⟨.i8, true, BitVec.ofNat 128 0x80⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numSaturatingMul .i8 true)
      [(i8Ty, .scalar ⟨.i8, true, BitVec.ofNat 128 0x80⟩),
       (i8Ty, .scalar ⟨.i8, true, BitVec.ofNat 128 0xff⟩)] i8Ty =
      .ok (.scalar ⟨.i8, true, BitVec.ofNat 128 0x7f⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numSaturatingMul .i128 true)
      [(i128Ty, .scalar i128Min), (i128Ty, .scalar i128NegOne)] i128Ty =
      .ok (.scalar i128Max, MemoryState.empty) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `core_contracts_num_count_zeros_complement`,
`core_contracts_num_swap_bytes_reverses`,
`core_contracts_num_reverse_bits_reverses`, and endian conversion guards:
`count_zeros` counts zero bits (`w.bitWidth - countOnesFrom`), `swap_bytes`
reverses bytes, `reverse_bits` reverses bits, `{to,from}_le` is identity on
little-endian, and `{to,from}_be` byte-swaps on little-endian. -/
theorem refute_core_contracts_num_endian_bits :
    let u8Ty : MirTy := .int .i8 false
    let i8Ty : MirTy := .int .i8 true
    let u16Ty : MirTy := .int .i16 false
    let i16Ty : MirTy := .int .i16 true
    let u32Ty : MirTy := .int .i32 false
    execCoreContractOp MemoryState.empty (.numCountZeros .i8 false)
      [(u8Ty, .scalar ⟨.i8, false, BitVec.ofNat 128 0⟩)] u32Ty =
      .ok (.scalar ⟨.i32, false, BitVec.ofNat 128 8⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numSwapBytes .i16 false)
      [(u16Ty, .scalar ⟨.i16, false, BitVec.ofNat 128 0x1234⟩)] u16Ty =
      .ok (.scalar ⟨.i16, false, BitVec.ofNat 128 0x3412⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numSwapBytes .i16 true)
      [(i16Ty, .scalar ⟨.i16, true, BitVec.ofNat 128 0xfffe⟩)] i16Ty =
      .ok (.scalar ⟨.i16, true, BitVec.ofNat 128 0xfeff⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numReverseBits .i8 false)
      [(u8Ty, .scalar ⟨.i8, false, BitVec.ofNat 128 0xb1⟩)] u8Ty =
      .ok (.scalar ⟨.i8, false, BitVec.ofNat 128 0x8d⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numReverseBits .i8 true)
      [(i8Ty, .scalar ⟨.i8, true, BitVec.ofNat 128 0x01⟩)] i8Ty =
      .ok (.scalar ⟨.i8, true, BitVec.ofNat 128 0x80⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numToLe .i16 false)
      [(u16Ty, .scalar ⟨.i16, false, BitVec.ofNat 128 0x1234⟩)] u16Ty =
      .ok (.scalar ⟨.i16, false, BitVec.ofNat 128 0x1234⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numFromLe .i16 false)
      [(u16Ty, .scalar ⟨.i16, false, BitVec.ofNat 128 0x1234⟩)] u16Ty =
      .ok (.scalar ⟨.i16, false, BitVec.ofNat 128 0x1234⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numToBe .i16 false)
      [(u16Ty, .scalar ⟨.i16, false, BitVec.ofNat 128 0x1234⟩)] u16Ty =
      .ok (.scalar ⟨.i16, false, BitVec.ofNat 128 0x3412⟩, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numFromBe .i16 false)
      [(u16Ty, .scalar ⟨.i16, false, BitVec.ofNat 128 0x3412⟩)] u16Ty =
      .ok (.scalar ⟨.i16, false, BitVec.ofNat 128 0x1234⟩, MemoryState.empty) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `core_mem_swap_endpoints_valid`: `mem::swap` validates both `&mut T`
endpoints (including owned heap buffers) before swapping, so swapping a
`Box<u8>` whose buffer dangles faults `.undefined`, while swapping a reference
type remains `.unsupported`. -/
theorem refute_core_mem_swap_endpoints_valid :
    let liveBoxBytes : List AllocByte :=
      match encodeValV2 profileV2TargetEndian (.box u8Ty)
          (.boxPtr ⟨some 3, 0, .isize⟩ none) with
      | .ok bs => bs
      | .error _ => []
    let deadBoxBytes : List AllocByte :=
      match encodeValV2 profileV2TargetEndian (.box u8Ty)
          (.boxPtr ⟨some 4, 0, .isize⟩ none) with
      | .ok bs => bs
      | .error _ => []
    let danglingSwapMem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 3, mutability := .mut,
              bytes := liveBoxBytes, live := true },
            { allocId := 2, alignLog2 := 3, mutability := .mut,
              bytes := deadBoxBytes, live := true },
            { allocId := 3, alignLog2 := 0, mutability := .mut,
              bytes := [.init 7 none], live := true },
            { allocId := 4, alignLog2 := 0, mutability := .mut,
              bytes := [.init 8 none], live := false } ],
        nextAllocId := 5 }
    execMemSwap danglingSwapMem (.box u8Ty)
        ⟨some 1, 0, .isize⟩ ⟨some 2, 0, .isize⟩ = .error .undefined ∧
    execMemSwap MemoryState.empty (.ref .shared u8Ty)
        ⟨some 9, 0, .isize⟩ ⟨some 10, 0, .isize⟩ = .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `core_mem_swap_ty_match`: `CoreCallOp.memSwap` refuses mismatched
operand pointee types or non-unit destinations with `.error .unsupported`. -/
theorem refute_core_mem_swap_ty_match :
    let u8PairMem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init 10 none], live := true },
            { allocId := 2, alignLog2 := 0, mutability := .mut,
              bytes := [.init 20 none], live := true } ],
        nextAllocId := 3 }
    execCoreContractOpInfallible u8PairMem (.memSwap u8Ty)
        [(.ref .mut u8Ty, .ptr ⟨some 1, 0, .isize⟩),
         (.ref .mut u8Ty, .ptr ⟨some 2, 0, .isize⟩)] .bool =
      .error .unsupported :=
  rfl

/-- Guard `core_mem_swap_spans_disjoint`: `mem::swap` faults `.undefined` on
same-location non-zero `&mut u8` swaps and on distinct `&mut Box<u8>` slots
sharing the same heap buffer, while disjoint `&mut u8` swaps succeed and
exchange the stored bytes. -/
theorem refute_core_mem_swap_spans_disjoint :
    let u8PairMem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init 10 none], live := true },
            { allocId := 2, alignLog2 := 0, mutability := .mut,
              bytes := [.init 20 none], live := true } ],
        nextAllocId := 3 }
    let sharedBoxBytes : List AllocByte :=
      match encodeValV2 profileV2TargetEndian (.box u8Ty)
          (.boxPtr ⟨some 3, 0, .isize⟩ none) with
      | .ok bs => bs
      | .error _ => []
    let aliasBoxMem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 3, mutability := .mut,
              bytes := sharedBoxBytes, live := true },
            { allocId := 2, alignLog2 := 3, mutability := .mut,
              bytes := sharedBoxBytes, live := true },
            { allocId := 3, alignLog2 := 0, mutability := .mut,
              bytes := [.init 7 none], live := true } ],
        nextAllocId := 4 }
    execMemSwap u8PairMem u8Ty ⟨some 1, 0, .isize⟩ ⟨some 1, 0, .isize⟩ =
      .error .undefined ∧
    execMemSwap aliasBoxMem (.box u8Ty) ⟨some 1, 0, .isize⟩ ⟨some 2, 0, .isize⟩ =
      .error .undefined ∧
    (match execMemSwap u8PairMem u8Ty ⟨some 1, 0, .isize⟩ ⟨some 2, 0, .isize⟩ with
     | .ok (.unit, m') =>
       match loadIndirectV2 m' u8Ty ⟨1, 0⟩, loadIndirectV2 m' u8Ty ⟨2, 0⟩ with
       | .ok (some (.scalar s1)), .ok (some (.scalar s2)) =>
         Nat.beq s1.bits.toNat 20 && Nat.beq s2.bits.toNat 10
       | _, _ => false
     | _ => false) = true :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `core_contracts_cmp_clamp_inverted_bounds_panics`,
`core_contracts_cmp_clamp_low_bound`, and
`core_contracts_cmp_clamp_high_bound`: `CoreCallOp.cmpClamp` returns
`.panicked` when `min > max`, clamps below `min` to `min`, and clamps above
`max` to `max`. -/
theorem refute_core_contracts_cmp_clamp :
    let i8Ty : MirTy := .int .i8 true
    let sNeg5 : ScalarVal := ⟨.i8, true, BitVec.ofNat 128 251⟩
    let sNeg2 : ScalarVal := ⟨.i8, true, BitVec.ofNat 128 254⟩
    let sPos1 : ScalarVal := ⟨.i8, true, BitVec.ofNat 128 1⟩
    let sPos4 : ScalarVal := ⟨.i8, true, BitVec.ofNat 128 4⟩
    (match execCoreContractOpOutcome MemoryState.empty (.cmpClamp .i8 true)
        [(i8Ty, .scalar sPos1), (i8Ty, .scalar sPos4), (i8Ty, .scalar sNeg2)]
        i8Ty with
     | .panicked => True
     | _ => False) ∧
    (match execCoreContractOpOutcome MemoryState.empty (.cmpClamp .i8 true)
        [(i8Ty, .scalar sNeg5), (i8Ty, .scalar sNeg2), (i8Ty, .scalar sPos1)]
        i8Ty with
     | .ok (.scalar sv) _ => Nat.beq sv.bits.toNat 254 = true
     | _ => False) ∧
    (match execCoreContractOpOutcome MemoryState.empty (.cmpClamp .i8 true)
        [(i8Ty, .scalar sPos4), (i8Ty, .scalar sNeg2), (i8Ty, .scalar sPos1)]
        i8Ty with
     | .ok (.scalar sv) _ => Nat.beq sv.bits.toNat 1 = true
     | _ => False) :=
  ⟨trivial, rfl, rfl⟩

/-- Guards `core_contract_ptr_write_mut_dst`, `core_contract_ptr_write_aligned`,
`core_contract_ptr_copy_prov_refused`, `core_contract_ptr_swap_mut_ptrs`, and
`core_contract_ptr_swap_prov_refused`: `ptrWrite` requires `*mut T` and pointee
alignment, `ptrSwap` requires mutable raw pointers, and both `execPtrCopy` and
`execPtrSwap` fail closed with `.unsupported` on provenance-bearing bytes. -/
theorem refute_core_contract_ptr_write_copy_swap_guards :
    let u8Ty : MirTy := .int .i8 false
    let u32Ty : MirTy := .int .i32 false
    let mem8 : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 2, mutability := .mut,
              bytes := [.init 1, .init 2, .init 3, .init 4,
                        .init 5, .init 6, .init 7, .init 8], live := true } ],
        nextAllocId := 2 }
    let memProv : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 0, mutability := .mut,
              bytes := [.init 7 (some 99), .init 8], live := true } ],
        nextAllocId := 2 }
    let p0 : PtrVal := ⟨some 1, 0, .isize⟩
    let p1 : PtrVal := ⟨some 1, 1, .isize⟩
    let vByte : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 9⟩
    let vU32 : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 0x12345678⟩
    execCoreContractOpInfallible mem8 (.ptrWrite u8Ty)
      [(.rawPtr .shared u8Ty, .ptr p0), (u8Ty, vByte)] .unit =
      .error .unsupported ∧
    execCoreContractOpInfallible mem8 (.ptrWrite u32Ty)
      [(.rawPtr .mut u32Ty, .ptr p1), (u32Ty, vU32)] .unit =
      .error .undefined ∧
    execPtrCopy memProv u8Ty p0 p1 1 = .error .unsupported ∧
    execCoreContractOpInfallible mem8 (.ptrSwap u8Ty)
      [(.rawPtr .shared u8Ty, .ptr p0), (.rawPtr .mut u8Ty, .ptr p1)] .unit =
      .error .unsupported ∧
    execPtrSwap memProv u8Ty p0 p1 = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `Result<(), core::fmt::Error>` payload enum type for `fmtWriteStr`
refutations. -/
noncomputable def fmtResTy : MirTy :=
  .adtEnum ⟨77, 1, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨78, 1, 0, [0]⟩ [.unit],
     .struct_ ⟨79, 1, 0, [0]⟩ [.struct_ ⟨80, 0, 0, []⟩ []]]

/-- Guards `core_fmt_write_str_dst_ty`, `core_fmt_write_str_fmt_ref_valid`,
`core_fmt_write_str_str_utf8`, and `core_fmt_write_str_choice_bounds`:
`validateFmtWriteStrArgs` and `execFmtWriteStrOutcome` validate the destination
type, `&mut Formatter` liveness/mutability, UTF-8 `&str` bytes, and demonic
choice bounds `c ∈ {0, 1, 2}`. -/
theorem refute_core_fmt_write_str_guards :
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 3, mutability := .mut,
              bytes := [.init 0 none], live := true },
            { allocId := 2, alignLog2 := 0, mutability := .shared,
              bytes := [.init 65 none], live := true },
            { allocId := 3, alignLog2 := 0, mutability := .shared,
              bytes := [.init 255 none], live := true } ],
        nextAllocId := 4 }
    let okArgs : List (MirTy × Val) :=
      [ (.ref .mut .fmtFormatter, .ptr ⟨some 1, 0, .isize⟩),
        (.ref .shared .str, .slicePtr ⟨some 2, 0, .isize⟩ 1) ]
    let danglingFmtArgs : List (MirTy × Val) :=
      [ (.ref .mut .fmtFormatter, .ptr ⟨none, 0, .isize⟩),
        (.ref .shared .str, .slicePtr ⟨some 2, 0, .isize⟩ 1) ]
    let badUtf8Args : List (MirTy × Val) :=
      [ (.ref .mut .fmtFormatter, .ptr ⟨some 1, 0, .isize⟩),
        (.ref .shared .str, .slicePtr ⟨some 3, 0, .isize⟩ 1) ]
    validateFmtWriteStrArgs mem okArgs .unit = .error .unsupported ∧
    validateFmtWriteStrArgs mem danglingFmtArgs fmtResTy = .error .undefined ∧
    validateFmtWriteStrArgs mem badUtf8Args fmtResTy = .error .unsupported ∧
    execFmtWriteStrOutcome mem okArgs fmtResTy 3 = .fault .unsupported ∧
    execFmtWriteStrOutcome mem okArgs fmtResTy 0 =
      .ok (.adtVal 0 (.tuple [.unit])) mem ∧
    execFmtWriteStrOutcome mem okArgs fmtResTy 1 =
      .ok (.adtVal 1 (.tuple [.tuple []])) mem ∧
    execFmtWriteStrOutcome mem okArgs fmtResTy 2 = .panicked :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `core_adt_option_zst_dangling_is_none`, `core_adt_option_take_shape`,
`core_adt_option_take_dst`, `core_adt_option_take_no_mir_option_layout`,
`core_adt_option_unwrap_shape`, `core_adt_option_unwrap_no_mir_option_layout`,
`core_adt_option_unwrap_payload_valid`, `core_adt_option_unwrap_check_val`,
`core_adt_option_unwrap_none_panics`, and
`core_adt_option_unwrap_vtable_refs_valid`. -/
theorem refute_core_adt_option_complete :
    let nzTy : MirTy := .nonZero .i32 false
    let nzOptTy : MirTy :=
      .adtEnum ⟨901, 4, 2, .isize, true, [0, 1], 0, .i32, false, 0, 4294967295,
        .niche 1 0 0 0⟩
        [.struct_ ⟨902, 4, 2, []⟩ [], .struct_ ⟨903, 4, 2, [0]⟩ [nzTy]]
    let refU8Ty : MirTy := .ref .shared u8Ty
    let refOptTy : MirTy :=
      .adtEnum ⟨904, 8, 3, .isize, true, [0, 1], 0, .i64, false, 0, 1, .direct⟩
        [.struct_ ⟨905, 8, 3, []⟩ [], .struct_ ⟨906, 8, 3, [0]⟩ [refU8Ty]]
    let dynRefTy : MirTy := .ref .shared (.dynTrait 1)
    let dynOptTy : MirTy :=
      .adtEnum ⟨907, 16, 3, .isize, true, [0, 1], 0, .i64, false, 0, 1, .direct⟩
        [.struct_ ⟨908, 16, 3, []⟩ [], .struct_ ⟨909, 16, 3, [0]⟩ [dynRefTy]]
    let tryOptU8Mem : MemoryState := {
      allocations := [dcAlloc 1 0 (tryOptTy tryU8Ty) (.adtVal 1 (.tuple [tryU8 7]))]
      nextAllocId := 2
    }
    execCoreContractOp MemoryState.empty (.optionIsNone .never)
      [(.ref .shared tryOptResidualTy, .ptr ⟨none, 1, .isize⟩)] .bool =
      .ok (.bool true, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.optionIsSome .never)
      [(.ref .shared tryOptResidualTy, .ptr ⟨none, 1, .isize⟩)] .bool =
      .ok (.bool false, MemoryState.empty) ∧
    (match execCoreContractOp seOptMem (.optionTake seETy)
        [(.ref .mut seOptTy, .ptr ⟨some 1, 0, .isize⟩)] seOptTy with
     | .ok (.adtVal 1 (.tuple [.adtVal 1 (.tuple [sv])]), m') =>
       match loadAdtRefVariantV2 m' .shared seOptTy ⟨some 1, 0, .isize⟩ with
       | .ok 0 => Nat.beq (match sv with | .scalar s => s.bits.toNat | _ => 99) 4
       | _ => false
     | _ => false) = true ∧
    execCoreContractOp seOptMem (.optionTake nzTy)
      [(.ref .mut seOptTy, .ptr ⟨some 1, 0, .isize⟩)] seOptTy =
      .error .unsupported ∧
    execCoreContractOp seOptMem (.optionTake seETy)
      [(.ref .mut seOptTy, .ptr ⟨some 1, 0, .isize⟩)] .unit =
      .error .unsupported ∧
    execCoreContractOp tryOptU8Mem (.optionTake tryU8Ty)
      [(.ref .mut (tryOptTy tryU8Ty), .ptr ⟨some 1, 0, .isize⟩)]
      (tryOptTy tryU8Ty) = .error .unsupported ∧
    execCoreContractOpOutcome MemoryState.empty (.optionUnwrap seETy)
      [(seOptTy, .adtVal 1 (.tuple [.adtVal 1 (.tuple [seU16 4])]))] seETy =
      .ok (.adtVal 1 (.tuple [seU16 4])) MemoryState.empty ∧
    execCoreContractOpOutcome MemoryState.empty (.optionUnwrap seETy)
      [(seOptTy, .adtVal 0 (.tuple []))] seETy = .panicked ∧
    execCoreContractOpOutcome MemoryState.empty (.optionUnwrap nzTy)
      [(seOptTy, .adtVal 0 (.tuple []))] nzTy = .fault .unsupported ∧
    execCoreContractOpOutcome MemoryState.empty (.optionUnwrap tryU8Ty)
      [(tryOptTy tryU8Ty, .adtVal 1 (.tuple [tryU8 7]))] tryU8Ty =
      .fault .unsupported ∧
    execCoreContractOpOutcome MemoryState.empty (.optionUnwrap refU8Ty)
      [(refOptTy, .adtVal 1 (.tuple [.ptr ⟨some 99, 0, .isize⟩]))] refU8Ty =
      .fault .undefined ∧
    execCoreContractOpOutcome MemoryState.empty (.optionUnwrap nzTy)
      [(nzOptTy, .adtVal 1 (.tuple [.scalar ⟨.i32, false, BitVec.ofNat 128 0⟩]))]
      nzTy = .fault .undefined ∧
    execCoreContractOpWithVTablesOutcome [] MemoryState.empty
      (.optionUnwrap dynRefTy)
      [(dynOptTy, .adtVal 1 (.tuple [.dynPtr ⟨none, 8, .isize⟩ 0]))] dynRefTy =
      .fault .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `core_result_unwrap_{shape, dst_ty, ok_data, err_data,
ok_payload_typed, ok_returns_payload, err_payload_typed, err_panics}`:
`.resultUnwrap` returns the payload of `Ok` with memory unchanged and panics
on `Err`. It refuses an argument that is not a `Result` of the op's types, a
destination other than the `Ok` type, and an `Ok` or `Err` type holding a
reference, all as `.unsupported`, and faults `.undefined` on an `Ok` or `Err`
payload that is not a value of its type. -/
theorem refute_core_result_unwrap_guards :
    let u8Ty : MirTy := .int .i8 false
    let u16Ty : MirTy := .int .i16 false
    let refTy : MirTy := .ref .shared u8Ty
    let kind : EnumTy :=
      { id := 1, discrWidth := .isize, discrSigned := true
      , tagRepr := .scalar .i8 false, discriminants := [0, 1, 2, 3, 4, 5] }
    let errTy : MirTy := .struct_ ⟨5, 1, 0, [0]⟩ [.enum kind]
    let resOf (okTy eTy : MirTy) : MirTy :=
      .adtEnum
        { id := 2, size := 16, alignLog2 := 3, discrWidth := .isize
        , discrSigned := true, discriminants := [0, 1], tagOffset := 0
        , tagWidth := .i8, tagSigned := false, tagValidStart := 0
        , tagValidEnd := 1, encoding := .direct }
        [.struct_ ⟨3, 16, 3, [8]⟩ [okTy], .struct_ ⟨4, 16, 3, [8]⟩ [eTy]]
    let resTy : MirTy := resOf u8Ty errTy
    let seven : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 7⟩
    let okV : Val := .adtVal 0 (.tuple [seven])
    let errV : Val := .adtVal 1 (.tuple [.tuple [.enumVal kind 2]])
    let mem : MemoryState := { allocations := [], nextAllocId := 1 }
    execCoreContractOpOutcome mem (.resultUnwrap u8Ty errTy)
      [(resTy, okV)] u8Ty = .ok seven mem ∧
    execCoreContractOpOutcome mem (.resultUnwrap u8Ty errTy)
      [(resTy, errV)] u8Ty = .panicked ∧
    execCoreContractOpOutcome mem (.resultUnwrap u16Ty errTy)
      [(resTy, okV)] u16Ty = .fault .unsupported ∧
    execCoreContractOpOutcome mem (.resultUnwrap u8Ty errTy)
      [(resTy, okV)] u16Ty = .fault .unsupported ∧
    execCoreContractOpOutcome mem (.resultUnwrap refTy errTy)
      [(resOf refTy errTy, okV)] refTy = .fault .unsupported ∧
    execCoreContractOpOutcome mem (.resultUnwrap u8Ty refTy)
      [(resOf u8Ty refTy, okV)] u8Ty = .fault .unsupported ∧
    execCoreContractOpOutcome mem (.resultUnwrap u8Ty errTy)
      [(resTy, .adtVal 0 (.tuple [.bool true]))] u8Ty = .fault .undefined ∧
    execCoreContractOpOutcome mem (.resultUnwrap u8Ty errTy)
      [(resTy, .adtVal 1 (.tuple [seven]))] u8Ty = .fault .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Slice-to-array conversions -/

/-- Live mutable 4-byte allocation with id `2` holding `bytes`. -/
private noncomputable def sliceBytesMem (bytes : List AllocByte) :
    MemoryState :=
  { allocations := [{
      allocId := 2
      alignLog2 := 0
      mutability := .mut
      bytes := bytes
      live := true
    }], nextAllocId := 3 }

/-- `sliceBytesMem` holding the initialized bytes `[10, 20, 30, 40]`. -/
private noncomputable def sliceInitMem : MemoryState :=
  sliceBytesMem [.init 10 none, .init 20 none, .init 30 none, .init 40 none]

/-- The implicit default takes no extra operand. An explicit fallback
is supplied even on Some, where the payload wins. -/
theorem refute_page_option_fallback :
    let w := MirTy.int .isize false
    let pick := fun (useDefault : Bool) (v : Option Val) (rest : List (MirTy × Val)) =>
      execCoreContractOpOutcome sliceInitMem (.optionFallback useDefault)
        ((.option w, .optionVal v) :: rest) w
    let arg := [(w, iteratorUsize 7)]
    pick false none arg = .ok (iteratorUsize 7) sliceInitMem ∧
    pick false (some (iteratorUsize 5)) arg = .ok (iteratorUsize 5) sliceInitMem ∧
    pick true none [] = .ok (iteratorUsize 0) sliceInitMem ∧
    pick true (some (iteratorUsize 5)) [] = .ok (iteratorUsize 5) sliceInitMem ∧
    pick true none arg = .fault .unsupported ∧
    pick false (some (iteratorUsize 5)) [] = .fault .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The captured null niche of `Option<&[u8]>`. -/
private def optBytes : MirTy :=
  .adtEnum
    { id := 7200, size := 16, alignLog2 := 3, discrWidth := .isize,
      discrSigned := true, discriminants := [0, 1], tagOffset := 0,
      tagWidth := .isize, tagSigned := false, tagValidStart := 0,
      tagValidEnd := 18446744073709551615, encoding := .niche 1 0 0 0 }
    [.struct_ ⟨7201, 16, 3, []⟩ [],
     .struct_ ⟨7202, 16, 3, [0]⟩ [.ref .shared (.slice (.int .i8 false))]]

/-- Only bounds failure yields None. A one-past empty slice is a valid
Some, while a dangling receiver faults even for a reversed range. -/
theorem refute_page_slice_get_range :
    let u8 : MirTy := .int .i8 false
    let get := fun (aid : Nat) (lo hi : UInt64) =>
      execCoreContractOpOutcome sliceInitMem (.sliceGetRange u8)
        [(.ref .shared (.slice u8), .slicePtr ⟨some aid, 0, .isize⟩ 4),
         (.range (.int .isize false), .range lo hi)] optBytes
    let found := fun (off n : UInt64) =>
      CoreCallOutcome.ok (.adtVal 1 (.tuple [.slicePtr ⟨some 2, off, .isize⟩ n])) sliceInitMem
    let missing := CoreCallOutcome.ok (.adtVal 0 (.tuple [])) sliceInitMem
    get 2 1 3 = found 1 2 ∧ get 2 4 4 = found 4 0 ∧
    get 2 2 1 = missing ∧ get 2 3 5 = missing ∧
    get 7 2 1 = .fault .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Each overlap uses the original source bytes. Moves preserve both
untouched ends of a page and reject invalid bounds before subtraction. -/
theorem refute_page_slice_copy_within :
    let u8 : MirTy := .int .i8 false
    let move := fun (lo hi : UInt64) (dest : Nat) =>
      execCoreContractOpOutcome sliceInitMem (.sliceCopyWithin u8)
        [(.ref .mut (.slice u8), .slicePtr ⟨some 2, 0, .isize⟩ 4),
         (.range (.int .isize false), .range lo hi),
         (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 dest⟩)] .unit
    move 0 3 1 = .ok .unit
      (sliceBytesMem [.init 10 none, .init 10 none, .init 20 none, .init 30 none]) ∧
    move 1 4 0 = .ok .unit
      (sliceBytesMem [.init 20 none, .init 30 none, .init 40 none, .init 40 none]) ∧
    move 0 1 2 = .ok .unit
      (sliceBytesMem [.init 10 none, .init 20 none, .init 10 none, .init 40 none]) ∧
    move 4 4 4 = .ok .unit sliceInitMem ∧
    move 3 2 0 = .panicked ∧ move 4 5 1 = .panicked ∧
    move 0 3 2 = .panicked ∧ move 2 2 5 = .panicked :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The last element is at offset three. `get` checks both the index's type
and the strict upper bound. A prefix one past the end panics on both a slice
and its backing array. -/
theorem refute_core_checked_slice_access :
    let u8 : MirTy := .int .i8 false
    let usize : MirTy := .int .isize false
    let slice : MirTy := .ref .shared (.slice u8)
    let out : MirTy := .option (.ref .shared u8)
    let p : PtrVal := ⟨some 2, 0, .isize⟩
    let arg := (slice, Val.slicePtr p 4)
    let range := (MirTy.rangeTo usize, Val.rangeTo 5)
    let m := sliceInitMem
    execCoreContractOpOutcome m (.sliceLast u8) [arg] out =
      .ok (.optionVal (some (.ptr ⟨some 2, 3, .isize⟩))) m ∧
    execCoreContractOpOutcome m (.sliceGet u8)
      [arg, (usize, .scalar ⟨.isize, false, 4⟩)] out =
      .ok (.optionVal none) m ∧
    execCoreContractOpOutcome m (.sliceGet u8)
      [arg, (usize, .scalar ⟨.i8, false, 1⟩)] out = .fault .unsupported ∧
    execCoreContractOpOutcome m (.sliceIndexRangeTo .shared u8)
      [arg, range] slice = .panicked ∧
    execCoreContractOpOutcome m (.sliceIndexRangeTo .shared u8)
      [(.ref .shared (.array u8 4), .ptr p), range] slice = .panicked :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A copy requires equal lengths. Mutable chunks require a writable
allocation even when the receiver carries the expected mutable type. -/
theorem refute_core_checked_slice_mutation :
    let u8 : MirTy := .int .i8 false
    let dst : MirTy := .ref .mut (.slice u8)
    execCoreContractOpOutcome sliceInitMem (.sliceCopyFromSlice u8)
      [(dst, .slicePtr ⟨some 2, 2, .isize⟩ 2),
       (.ref .shared (.slice u8), .slicePtr ⟨some 2, 0, .isize⟩ 1)]
      .unit = .panicked ∧
    execCoreContractOpOutcome sharedInit2Mem (.sliceAsChunksMut u8 2)
      [(dst, .slicePtr ⟨some 1, 0, .isize⟩ 2)]
      (.tuple [.ref .mut (.slice (.array u8 2)), dst]) = .fault .undefined :=
  ⟨rfl, rfl⟩

/-- `core::array::TryFromSliceError` as capture lowers it. -/
private noncomputable def sliceErrTy : MirTy :=
  .struct_ ⟨7101, 0, 0, [0]⟩ [.unit]

/-- `Result<ok, err>` of `size` bytes aligned to `2^alignLog2`: a `u8` tag at
offset 0, the `Ok` payload at `okOffset`, and the `Err` payload at offset 1. -/
private noncomputable def sliceResTy (size alignLog2 okOffset : Nat)
    (ok err : MirTy) : MirTy :=
  .adtEnum
    { id := 7103, size := size, alignLog2 := alignLog2
    , discrWidth := .isize, discrSigned := true, discriminants := [0, 1]
    , tagOffset := 0, tagWidth := .i8, tagSigned := false
    , tagValidStart := 0, tagValidEnd := 1, encoding := .direct }
    [.struct_ ⟨7104, size, alignLog2, [okOffset]⟩ [ok],
      .struct_ ⟨7105, size, alignLog2, [1]⟩ [err]]

/-- Guards `core_slice_first_chunk_len_check`,
`core_slice_last_chunk_len_check`, `core_slice_last_chunk_offset`,
`core_slice_as_chunks_zero_panics`, `core_slice_as_chunks_split_offset`,
`core_slice_as_chunks_chunk_count`, and `core_slice_as_chunks_rest_len`: on
the four-byte slice, `first_chunk` and
`last_chunk` return `None` for a chunk longer than the slice and a reference
`len - n` elements in for `last_chunk`, and `as_chunks::<3>` returns one
chunk and a one-element remainder three elements in, while `as_chunks::<0>`
panics. -/
theorem refute_core_slice_chunk_guards :
    let u8 : MirTy := .int .i8 false
    let m := sliceInitMem
    let pAt (k : UInt64) : PtrVal := ⟨some 2, k, .isize⟩
    let arg : List (MirTy × Val) :=
      [(.ref .shared (.slice u8), .slicePtr (pAt 0) 4)]
    let optTy (n : Nat) : MirTy := .option (.ref .shared (.array u8 n))
    let chunksTy (n : Nat) : MirTy :=
      .tuple [.ref .shared (.slice (.array u8 n)), .ref .shared (.slice u8)]
    execCoreContractOpOutcome m (.sliceFirstChunk u8 3) arg (optTy 3) =
      .ok (.optionVal (some (.ptr (pAt 0)))) m ∧
    execCoreContractOpOutcome m (.sliceFirstChunk u8 5) arg (optTy 5) =
      .ok (.optionVal none) m ∧
    execCoreContractOpOutcome m (.sliceLastChunk u8 3) arg (optTy 3) =
      .ok (.optionVal (some (.ptr (pAt 1)))) m ∧
    execCoreContractOpOutcome m (.sliceLastChunk u8 5) arg (optTy 5) =
      .ok (.optionVal none) m ∧
    execCoreContractOpOutcome m (.sliceAsChunks u8 3) arg (chunksTy 3) =
      .ok (.tuple [.slicePtr (pAt 0) 1, .slicePtr (pAt 3) 1]) m ∧
    execCoreContractOpOutcome m (.sliceAsChunks u8 0) arg (chunksTy 0) =
      .panicked :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `core_slice_chunk_precheck_elem_size`,
`core_slice_last_chunk_elem_size`, and `core_slice_as_chunks_elem_size`: on a
slice of four `u16` elements (eight bytes in a 2-aligned allocation),
`last_chunk::<1>` and the remainder of `as_chunks::<3>` start three elements,
so six bytes, into the slice. -/
theorem refute_core_slice_chunk_elem_size :
    let u16 : MirTy := .int .i16 false
    let m : MemoryState :=
      { allocations := [{
          allocId := 2
          alignLog2 := 1
          mutability := .mut
          bytes := [.init 1 none, .init 0 none, .init 2 none, .init 0 none,
            .init 3 none, .init 0 none, .init 4 none, .init 0 none]
          live := true
        }], nextAllocId := 3 }
    let pAt (k : UInt64) : PtrVal := ⟨some 2, k, .isize⟩
    let arg : List (MirTy × Val) :=
      [(.ref .shared (.slice u16), .slicePtr (pAt 0) 4)]
    execCoreContractOpOutcome m (.sliceLastChunk u16 1) arg
      (.option (.ref .shared (.array u16 1))) =
      .ok (.optionVal (some (.ptr (pAt 6)))) m ∧
    execCoreContractOpOutcome m (.sliceAsChunks u16 3) arg
      (.tuple [.ref .shared (.slice (.array u16 3)),
        .ref .shared (.slice u16)]) =
      .ok (.tuple [.slicePtr (pAt 0) 1, .slicePtr (pAt 6) 1]) m :=
  ⟨rfl, rfl⟩

/-- Guards `core_slice_chunk_ref_valid`, `core_slice_first_chunk_shared_arg`,
`core_slice_first_chunk_len_ty`, `core_slice_last_chunk_elem_ty`,
`core_slice_as_chunks_rest_elem`, `core_slice_chunk_elem_sized_no_ref`, and
`core_slice_chunk_size_bound`: a dangling slice faults `.undefined`, and a
mutable slice argument, a destination length or element type that disagrees
with the op, an element type that is not sized ref-free data (here a
one-byte struct), and a chunk of `isize::MAX + 1` bytes are `.unsupported`. -/
theorem refute_core_slice_chunk_fail_closed :
    let u8 : MirTy := .int .i8 false
    let s8 : MirTy := .struct_ ⟨5, 1, 0, [0]⟩ [u8]
    let m := sliceInitMem
    let p : PtrVal := ⟨some 2, 0, .isize⟩
    let dangling : PtrVal := ⟨some 9, 0, .isize⟩
    let arg : List (MirTy × Val) := [(.ref .shared (.slice u8), .slicePtr p 4)]
    let optTy (n : Nat) : MirTy := .option (.ref .shared (.array u8 n))
    let huge := Nat.pow 2 63
    execCoreContractOpOutcome m (.sliceFirstChunk u8 2)
      [(.ref .shared (.slice u8), .slicePtr dangling 4)] (optTy 2) =
      .fault .undefined ∧
    execCoreContractOpOutcome m (.sliceFirstChunk u8 2)
      [(.ref .mut (.slice u8), .slicePtr p 4)] (optTy 2) =
      .fault .unsupported ∧
    execCoreContractOpOutcome m (.sliceFirstChunk u8 2) arg (optTy 3) =
      .fault .unsupported ∧
    execCoreContractOpOutcome m (.sliceLastChunk u8 2) arg
      (.option (.ref .shared (.array .bool 2))) = .fault .unsupported ∧
    execCoreContractOpOutcome m (.sliceAsChunks u8 2) arg
      (.tuple [.ref .shared (.slice (.array u8 2)),
        .ref .shared (.slice .bool)]) = .fault .unsupported ∧
    execCoreContractOpOutcome m (.sliceFirstChunk s8 2)
      [(.ref .shared (.slice s8), .slicePtr p 4)]
      (.option (.ref .shared (.array s8 2))) = .fault .unsupported ∧
    execCoreContractOpOutcome m (.sliceFirstChunk u8 huge) arg (optTy huge) =
      .fault .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `core_slice_as_chunks_elem_nonempty`,
`core_slice_as_chunks_elem_data`, `core_slice_as_chunks_elem_freeze`,
`core_slice_as_chunks_elem_kind`, and `core_slice_chunk_elem_default`:
`as_chunks` splits a slice of two-byte arrays and refuses arrays of no bytes,
arrays that are not plain data, arrays with interior mutability, and structs.
`first_chunk` refuses the two-byte arrays that `as_chunks` splits. -/
theorem refute_core_slice_as_chunks_array_elem :
    let u8 : MirTy := .int .i8 false
    let m := sliceInitMem
    let p (k : UInt64) : PtrVal := ⟨some 2, k, .isize⟩
    let arg (elem : MirTy) (len : UInt64) : List (MirTy × Val) :=
      [(.ref .shared (.slice elem), .slicePtr (p 0) len)]
    let split (elem : MirTy) (len : UInt64) :=
      execCoreContractOpOutcome m (.sliceAsChunks elem 1) (arg elem len)
        (.tuple [.ref .shared (.slice (.array elem 1)),
          .ref .shared (.slice elem)])
    let u8x2 : MirTy := .array u8 2
    split u8x2 2 = .ok (.tuple [.slicePtr (p 0) 2, .slicePtr (p 4) 0]) m ∧
    split (.array u8 0) 2 = .fault .unsupported ∧
    split (.array (.option .bool) 2) 1 = .fault .unsupported ∧
    split (.array (.atomic u8) 2) 2 = .fault .unsupported ∧
    split (.struct_ ⟨5, 1, 0, [0]⟩ [u8]) 4 = .fault .unsupported ∧
    execCoreContractOpOutcome m (.sliceFirstChunk u8x2 1) (arg u8x2 2)
      (.option (.ref .shared (.array u8x2 1))) = .fault .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `core_array_ref_try_from_slice_err_ty`,
`core_array_ref_try_from_slice_len_check`, `core_try_from_slice_error_shape`,
`core_array_try_from_slice_data`, and `core_array_try_from_slice_len_check`:
the slice-to-array `TryFrom` conversions return `Ok` only for a slice of
exactly `n` elements and `Err(TryFromSliceError(()))` otherwise, and refuse an
error type other than `TryFromSliceError` and a by-value array that is not
plain data. A slice over uninitialized bytes faults `.undefined` (it is not a
valid `&[u8]`). -/
theorem refute_core_slice_to_array_guards :
    let u8 : MirTy := .int .i8 false
    let optBool : MirTy := .option .bool
    let m := sliceInitMem
    let uninitMem := sliceBytesMem [.uninit, .uninit, .uninit, .uninit]
    let p : PtrVal := ⟨some 2, 0, .isize⟩
    let arg : List (MirTy × Val) := [(.ref .shared (.slice u8), .slicePtr p 4)]
    let refRes (n : Nat) (e : MirTy) : MirTy :=
      sliceResTy 16 3 8 (.ref .shared (.array u8 n)) e
    let valRes (elem : MirTy) (n : Nat) : MirTy :=
      sliceResTy (n + 1) 0 1 (.array elem n) sliceErrTy
    let errV : Val := .adtVal 1 (.tuple [.tuple [.unit]])
    let byte (k : Nat) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 k⟩
    execCoreContractOpOutcome m (.arrayRefTryFromSlice u8 4) arg
      (refRes 4 sliceErrTy) = .ok (.adtVal 0 (.tuple [.ptr p])) m ∧
    execCoreContractOpOutcome m (.arrayRefTryFromSlice u8 3) arg
      (refRes 3 sliceErrTy) = .ok errV m ∧
    execCoreContractOpOutcome m (.arrayRefTryFromSlice u8 4) arg
      (refRes 4 (.struct_ ⟨7101, 1, 0, [0]⟩ [u8])) = .fault .unsupported ∧
    execCoreContractOpOutcome m (.arrayTryFromSlice u8 4) arg (valRes u8 4) =
      .ok (.adtVal 0 (.tuple [.array [byte 10, byte 20, byte 30, byte 40]])) m ∧
    execCoreContractOpOutcome m (.arrayTryFromSlice u8 2) arg (valRes u8 2) =
      .ok errV m ∧
    execCoreContractOpOutcome uninitMem (.arrayTryFromSlice u8 4) arg
      (valRes u8 4) = .fault .undefined ∧
    execCoreContractOpOutcome m (.arrayTryFromSlice optBool 0)
      [(.ref .shared (.slice optBool), .slicePtr p 0)] (valRes optBool 0) =
      .fault .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `core_result_unwrap_ok_refs_valid`,
`core_shared_array_ref_shared`, and `core_shared_array_ref_elem`:
`.resultUnwrap` of a `Result<&[u8; 4], TryFromSliceError>` returns a valid
`Ok` reference and faults `.undefined` on a dangling one, and refuses an `Ok`
type that is a mutable array reference or an array reference whose elements
hold references. -/
theorem refute_core_result_unwrap_array_ref_guards :
    let u8 : MirTy := .int .i8 false
    let m := sliceInitMem
    let p : PtrVal := ⟨some 2, 0, .isize⟩
    let dangling : PtrVal := ⟨some 9, 0, .isize⟩
    let refTy : MirTy := .ref .shared (.array u8 4)
    let mutRefTy : MirTy := .ref .mut (.array u8 4)
    let refRefTy : MirTy := .ref .shared (.array (.ref .shared u8) 1)
    let unwrap (okTy : MirTy) (ptr : PtrVal) : CoreCallOutcome :=
      execCoreContractOpOutcome m (.resultUnwrap okTy sliceErrTy)
        [(sliceResTy 16 3 8 okTy sliceErrTy, .adtVal 0 (.tuple [.ptr ptr]))]
        okTy
    unwrap refTy p = .ok (.ptr p) m ∧
    unwrap refTy dangling = .fault .undefined ∧
    unwrap mutRefTy p = .fault .unsupported ∧
    unwrap refRefTy p = .fault .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Prefix comparison, unsigned order, equal-length and length-only paths.
Here the next byte after the common prefix is deliberately different. -/
theorem refute_page_byte_slice_cmp :
    let m : MemoryState :=
      { allocations := [{
          allocId := 1, alignLog2 := 0, mutability := .shared,
          bytes := [.init 127 none, .init 128 none, .init 127 none, .init 127 none]
        }], nextAllocId := 2 }
    let ty := MirTy.ref .shared (.slice (.int .i8 false))
    let a := (ty, Val.slicePtr ⟨some 1, 0, .isize⟩ 2)
    let b := (ty, Val.slicePtr ⟨some 1, 2, .isize⟩ 2)
    let c := (ty, Val.slicePtr ⟨some 1, 0, .isize⟩ 1)
    let run (op : BinOp) (x y : MirTy × Val) (dst : MirTy) :=
      execCoreContractOp m (.byteSliceCmp op false) [x, y] dst
    run .cmp a b .ordering = .ok (.ordering .greater, m) ∧
    run .cmp c b .ordering = .ok (.ordering .less, m) ∧
    run .cmp b b .ordering = .ok (.ordering .equal, m) ∧
    run .lt b a .bool = .ok (.bool true, m) ∧
    run .ne c b .bool = .ok (.bool true, m) ∧
    run .eq a b .bool = .ok (.bool false, m) ∧
    run .ge a a .bool = .ok (.bool true, m) ∧
    run .cmp b b .bool = .error .unsupported ∧
    run .add a b .bool = .error .unsupported ∧
    byteCmpReadSize .eq 2 1 = 0 ∧ byteCmpReadSize .le 2 1 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A negative ordering has tag 255. Test its sign as an i8. -/
theorem refute_page_ordering_test :
    let run (op : BinOp) (v : OrderingVal) :=
      execCoreContractOp MemoryState.empty (.orderingTest op)
        [(.ordering, .ordering v)] .bool
    run .lt .less = .ok (.bool true, MemoryState.empty) ∧
    run .le .equal = .ok (.bool true, MemoryState.empty) ∧
    run .gt .less = .ok (.bool false, MemoryState.empty) ∧
    run .ge .less = .ok (.bool false, MemoryState.empty) ∧
    run .eq .equal = .ok (.bool true, MemoryState.empty) ∧
    run .ne .greater = .ok (.bool true, MemoryState.empty) ∧
    run .cmp .less = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Check derived equality on the decoded tags, including the invalid tag 2. -/
theorem refute_page_ordering_eq :
    let m : MemoryState :=
      { allocations := [{
          allocId := 1, alignLog2 := 0, mutability := .shared,
          bytes := [.init 255 none, .init 0 none, .init 255 none, .init 2 none]
        }], nextAllocId := 2 }
    let arg := fun (off : UInt64) =>
      (MirTy.ref .shared .ordering, Val.ptr ⟨some 1, off, .isize⟩)
    let run := fun op off =>
      execCoreContractOp m (.orderingEq op) [arg 0, arg off] .bool
    run false 1 = .ok (.bool false, m) ∧
    run true 1 = .ok (.bool true, m) ∧
    run false 2 = .ok (.bool true, m) ∧
    run true 3 = .error .undefined :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- An array view preserves the offset and measures the length in elements. -/
theorem refute_page_array_as_slice :
    let elem := MirTy.int .i8 false
    let p : PtrVal := ⟨some 1, 1, .isize⟩
    let run := fun n dst =>
      execCoreContractOp sharedInit2Mem .arrayAsSlice
        [(.ref .shared (.array elem n), .ptr p)] dst
    run 1 (.ref .shared (.slice elem)) = .ok (.slicePtr p 1, sharedInit2Mem) ∧
    run 2 (.ref .shared (.slice elem)) = .error .undefined ∧
    run 1 (.ref .mut (.slice elem)) = .error .unsupported ∧
    run 1 (.ref .shared (.slice (.int .i8 true))) = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

private def keyBound (t : MirTy) (size : Nat) : MirTy :=
  .adtEnum ⟨11, size, 3, .isize, true, [0, 1, 2], 0, .i64, false, 0, 2, .direct⟩
    [.struct_ ⟨12, size, 3, [8]⟩ [t], .struct_ ⟨13, size, 3, [8]⟩ [t],
     .struct_ ⟨14, size, 3, []⟩ []]

private noncomputable def callBound (v : Val) (dst : MirTy) :=
  let ty := keyBound (.int .isize false) 16
  let bs := match encodeValV2 profileV2TargetEndian ty v with
    | .ok xs => xs
    | .error _ => []
  let a : Allocation :=
    { allocId := 1, alignLog2 := 3, mutability := .mut, bytes := bs }
  let m : MemoryState := { allocations := [a], nextAllocId := 2 }
  execCoreContractOpInfallible m .boundAsRef
    [(.ref .shared ty, .ptr ⟨some 1, 0, .isize⟩)] dst

private noncomputable def boundResult (v : Val) (dst : MirTy) : Option Val :=
  match callBound v dst with
  | .ok (r, _) => some r
  | .error _ => none

/-- as_ref must keep the variant, use the payload's offset, and never
borrow inactive storage from an unbounded endpoint. -/
theorem refute_page_bound_as_ref :
    let val := fun i => Val.adtVal i (.tuple [.scalar ⟨.isize, false, 99⟩])
    let ptr := fun i => Val.adtVal i (.tuple [.ptr ⟨some 1, 8, .isize⟩])
    let noKey := Val.adtVal 2 (.tuple [])
    let dst := keyBound (.ref .shared (.int .isize false)) 16
    boundResult (val 0) dst = some (ptr 0) ∧
    boundResult (val 1) dst = some (ptr 1) ∧
    boundResult noKey dst = some noKey ∧
    callBound (val 0) (keyBound (.ref .mut (.int .isize false)) 16) =
      .error .unsupported ∧
    callBound noKey (keyBound (.ref .shared (.vec (.int .i8 false))) 16) =
      .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The store-specific borrowing cases leave the existing range loan
in place. Only the present variant yields a pointer into the allocation. -/
theorem refute_cursor_range_borrow :
    let range := MirTy.range (.int .isize false)
    let ty := MirTy.adtEnum
      ⟨60, 24, 3, .isize, true, [0, 1], 0, .i64, false, 0, 1, .direct⟩
      [.struct_ ⟨61, 24, 3, []⟩ [], .struct_ ⟨62, 24, 3, [8]⟩ [range]]
    let dst := MirTy.option (.ref .shared range)
    let m : MemoryState := {
      allocations := [
        dcAlloc 1 3 ty (.adtVal 1 (.tuple [.range 1 2])),
        dcAlloc 2 3 ty (.adtVal 0 (.tuple []))]
      nextAllocId := 3 }
    let call := fun id =>
      execCoreContractOpOutcome m (.optionBorrow .shared range)
        [(.ref .shared ty, .ptr ⟨some id, 0, .isize⟩)] dst
    call 1 = .ok (.optionVal (some (.ptr ⟨some 1, 8, .isize⟩))) m ∧
    call 2 = .ok (.optionVal none) m ∧ call 3 = .fault .undefined :=
  ⟨rfl, rfl, rfl⟩

/-- A false flag discards its eager argument. A true flag returns even
the smallest index. Both inputs require the same result type. -/
theorem refute_cursor_bool_then_some :
    let word := MirTy.int .isize false
    let zero := Val.scalar ⟨.isize, false, 0⟩
    let m := MemoryState.empty
    let call := fun b dst =>
      execCoreContractOp m .boolThenSome [(.bool, .bool b), (word, zero)] dst
    call false (.option word) = .ok (.optionVal none, m) ∧
    call true (.option word) = .ok (.optionVal (some zero), m) ∧
    call false word = .error .unsupported :=
  ⟨rfl, rfl, rfl⟩

private def cursorOption (leaf : MirTy) : MirTy :=
  .adtEnum ⟨7111, 32, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨7112, 32, 3, []⟩ [], .struct_ ⟨7113, 32, 3, [8]⟩ [leaf]]

/-- The mapper wraps the entire leaf in Some. It cannot swallow an
error, change the success type or change the error type. -/
theorem refute_cursor_result_map_some :
    let word := MirTy.int .isize false
    let page := MirTy.opaqueHandle ⟨7114, 8, 3, []⟩
    let leaf := MirTy.struct_ ⟨7115, 24, 3, [0, 8, 16]⟩ [page, word, word]
    let u8 := MirTy.int .i8 false
    let m := MemoryState.empty
    let call := fun v ty err =>
      execCoreContractOp m .resultMapSome [(sliceResTy 32 3 8 leaf u8, v)]
        (sliceResTy 40 3 8 (cursorOption ty) err)
    let fields := Val.tuple [.tuple [.bytes (List.replicate 8 (.init 7 none)),
      Val.scalar ⟨.isize, false, 1⟩, Val.scalar ⟨.isize, false, 2⟩]]
    let err := Val.adtVal 1 (.tuple [.scalar ⟨.i8, false, 9⟩])
    call (.adtVal 0 fields) leaf u8 =
      .ok (.adtVal 0 (.tuple [.adtVal 1 fields]), m) ∧
    call err leaf u8 = .ok (err, m) ∧
    call err word u8 = .error .unsupported ∧
    call err leaf .bool = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

private def pathLeaf : MirTy :=
  let word := MirTy.int .isize false
  let page := MirTy.opaqueHandle ⟨7114, 8, 3, []⟩
  .struct_ ⟨7115, 24, 3, [0, 8, 16]⟩ [page, word, word]

private def pathResult (n : Nat) (ok : MirTy) : MirTy :=
  .adtEnum ⟨7116, n, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨7117, n, 3, [8]⟩ [ok],
      .struct_ ⟨7118, n, 3, [8]⟩ [.vec (.int .i8 false)]]

-- The outer Result and Vec header are well typed in both cases. A
-- non-empty allocation must also be present in the input memory.
theorem refute_cursor_owned_error :
    let m := MemoryState.empty
    let good := Val.adtVal 1 (.tuple [.vec ⟨none, 1, .isize⟩ 0 0])
    let bad := Val.adtVal 1 (.tuple [.vec ⟨some 9, 0, .isize⟩ 1 1])
    let call := fun v => execCoreContractOp m .resultMapSome
      [(pathResult 32 pathLeaf, v)] (pathResult 40 (cursorOption pathLeaf))
    checkValV2 bad (pathResult 32 pathLeaf) = true ∧
    call good = .ok (good, m) ∧
    call bad = .error .undefined :=
  ⟨rfl, rfl, rfl⟩

private noncomputable def indexStorage (xs : List Nat) : MemoryState :=
  let bytes := xs.flatMap fun i =>
    match encodeValV2 profileV2TargetEndian (.int .isize false)
        (.scalar ⟨.isize, false, BitVec.ofNat 128 i⟩) with
    | .ok bs => bs
    | .error _ => []
  { allocations := [⟨1, 3, .mut, bytes, true⟩], nextAllocId := 2 }

/-- A reflexive borrow preserves the exact slot and type. A valid
word reference cannot be returned as a reference to a slice slot. -/
theorem refute_cursor_borrow_key :
    let m := indexStorage [3, 5]
    let w := MirTy.ref .shared (.int .i64 false)
    let p := Val.ptr ⟨some 1, 8, .isize⟩
    let call := fun v dst => execCoreContractOpInfallible m .borrowKey [(w, v)] dst
    call p w = .ok (p, m) ∧
    call p (.ref .shared (.ref .shared (.slice (.int .i8 false)))) =
      .error .unsupported ∧
    call (.ptr ⟨some 1, 16, .isize⟩) w = .error .undefined :=
  ⟨rfl, rfl, rfl⟩

/-- A unit-aligned, zero-sized receiver needs no backing allocation.
The empty result still has the exact type of a borrowed key bound. -/
theorem refute_cursor_range_full_bound :
    let m := MemoryState.empty
    let call := fun k => execCoreContractOpInfallible m .rangeFullBound
      [(.ref .shared (.struct_ ⟨15, 0, 0, []⟩ []), .ptr ⟨none, 1, .isize⟩)]
      (keyBound k 16)
    call (.ref .shared (.int .i64 false)) = .ok (.adtVal 2 (.tuple []), m) ∧
    call (.ref .shared (.ref .shared (.slice (.int .i8 false)))) =
      .ok (.adtVal 2 (.tuple []), m) ∧
    call (.ref .mut (.int .i64 false)) = .error .unsupported :=
  ⟨rfl, rfl, rfl⟩

/-- Keep the payload type, discriminants and receiver. Move just the
inactive Included slot beyond the end of the enum. No variant may
be written through that descriptor, including Unbounded. -/
theorem refute_cursor_endpoint_layout :
    let m := MemoryState.empty
    let k := MirTy.ref .shared (.int .i64 false)
    let call := fun pos => execCoreContractOpInfallible m .rangeFullBound
      [(.ref .shared (.struct_ ⟨15, 0, 0, []⟩ []), .ptr ⟨none, 1, .isize⟩)]
      (.adtEnum ⟨11, 16, 3, .isize, true, [0, 1, 2], 0, .i64, false, 0, 2, .direct⟩
        [.struct_ ⟨12, 16, 3, [pos]⟩ [k], .struct_ ⟨13, 16, 3, [8]⟩ [k],
         .struct_ ⟨14, 16, 3, []⟩ []])
    call 8 = .ok (.adtVal 2 (.tuple []), m) ∧ call 16 = .error .unsupported :=
  ⟨rfl, rfl⟩

private def endpointTags (t : MirTy) (lo hi : Nat) (enc : AdtTagEncoding) : MirTy :=
  .adtEnum ⟨11, 16, 3, .isize, true, [0, 1, 2], 0, .i64, false, lo, hi, enc⟩
    [.struct_ ⟨12, 16, 3, [8]⟩ [t], .struct_ ⟨13, 16, 3, [8]⟩ [t],
     .struct_ ⟨14, 16, 3, []⟩ []]

/-- Check all three tags, including the unused ones. The valid interval
can wrap. A wrapping interval from 2 through 0 misses just Excluded. -/
theorem refute_cursor_endpoint_valid :
    let m := MemoryState.empty
    let k := MirTy.ref .shared (.int .i64 false)
    let call := fun lo hi enc => execCoreContractOpInfallible m .rangeFullBound
      [(.ref .shared (.struct_ ⟨15, 0, 0, []⟩ []), .ptr ⟨none, 1, .isize⟩)]
      (endpointTags k lo hi enc)
    call 3 2 .direct = .ok (.adtVal 2 (.tuple []), m) ∧
    call 0 1 .direct = .error .unsupported ∧
    call 1 2 .direct = .error .unsupported ∧
    call 2 0 .direct = .error .unsupported ∧
    call 0 2 (.niche 1 0 2 0) = .error .unsupported ∧
    callBound (.adtVal 2 (.tuple []))
      (endpointTags (.ref .shared (.int .isize false)) 0 1 .direct) =
        .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Put the start after the end in memory. A half-open interval uses
the recorded offset of each key, even at a nonzero base. -/
theorem refute_cursor_range_key_bound :
    let m := indexStorage [0, 7, 2]
    let word := MirTy.int .i64 false
    let pair := MirTy.struct_ ⟨16, 16, 3, [8, 0]⟩ [word, word]
    let call := fun endKey off => execCoreContractOpInfallible m
      (.rangeKeyBound endKey) [(.ref .shared pair, .ptr ⟨some 1, off, .isize⟩)]
      (keyBound (.ref .shared word) 16)
    call false 8 = .ok (.adtVal 0 (.tuple [.ptr ⟨some 1, 16, .isize⟩]), m) ∧
    call true 8 = .ok (.adtVal 1 (.tuple [.ptr ⟨some 1, 8, .isize⟩]), m) ∧
    call true 16 = .error .undefined :=
  ⟨rfl, rfl, rfl⟩

/-- Empty and single-element slices leave memory unchanged. Swaps do
not touch the odd middle element or the unused tail of the buffer. -/
theorem refute_cursor_slice_reverse_word :
    let m := indexStorage [9, 2, 4, 7]
    let call := fun n dst =>
      execCoreContractOpOutcome m .sliceReverseWord
        [(.ref .mut (.slice (.int .isize false)), .slicePtr ⟨some 1, 0, .isize⟩ n)] dst
    call 0 .unit = .ok .unit m ∧ call 1 .unit = .ok .unit m ∧
    call 3 .unit = .ok .unit (indexStorage [4, 2, 9, 7]) ∧
    call 4 .unit = .ok .unit (indexStorage [7, 4, 2, 9]) ∧
    call 5 .unit = .fault .undefined ∧ call 0 .bool = .fault .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A zero-length slice returns None. Check the loan over the entire
slice even though the result can only point at its first element. -/
theorem refute_cursor_slice_first_word :
    let word := MirTy.int .isize false
    let p := PtrVal.mk (some 1) 0 .isize
    let m := indexStorage [7, 3]
    let dst := MirTy.option (.ref .shared word)
    let call := fun n ty =>
      execCoreContractOpOutcome m .sliceFirstWord
        [(.ref .shared (.slice word), .slicePtr p n)] ty
    call 0 dst = .ok (.optionVal none) m ∧
    call 2 dst = .ok (.optionVal (some (.ptr p))) m ∧
    call 3 dst = .fault .undefined ∧
    call 1 (.option (.ref .mut word)) = .fault .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

private noncomputable def indexSlot (id : Nat) (v : Option Val) : Allocation :=
  let ty := MirTy.option (.ref .shared (.int .isize false))
  let bytes := match encodeValV2 profileV2TargetEndian ty (.optionVal v) with
    | .ok bs => bs
    | .error _ => []
  ⟨id, 3, .shared, bytes, true⟩

/-- The first index has the lower address but the greater value.
None sorts below both indices and is never greater than itself. -/
theorem refute_cursor_option_gt_word_ref :
    let mem := indexStorage [8, 3]
    let a := indexSlot 2 (some (.ptr ⟨some 1, 0, .isize⟩))
    let b := indexSlot 3 (some (.ptr ⟨some 1, 8, .isize⟩))
    let m := { mem with allocations := mem.allocations ++
      [a, b, indexSlot 4 none], nextAllocId := 5 }
    let arg := fun id =>
      (MirTy.ref .shared (.option (.ref .shared (.int .isize false))),
       Val.ptr ⟨some id, 0, .isize⟩)
    let gt := fun l r => execCoreContractOp m .optionGtWordRef [arg l, arg r] .bool
    gt 2 3 = .ok (.bool true, m) ∧ gt 3 2 = .ok (.bool false, m) ∧
    gt 2 2 = .ok (.bool false, m) ∧ gt 3 4 = .ok (.bool true, m) ∧
    gt 4 2 = .ok (.bool false, m) ∧ gt 4 4 = .ok (.bool false, m) ∧
    gt 4 5 = .error .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end GuardMutation
