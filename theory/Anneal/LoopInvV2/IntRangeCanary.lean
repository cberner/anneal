-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Trusted.MirSemantics.CoreContracts
public import Trusted.MirAst.Body

/-!
# Canaries for ranges over signed integers

The bounds are written as the bits of the type, so `0xFFFE` is `-2` as an `i16`.
The layouts are named, because the bounds and the writes depend on them.
-/

@[expose] public section

namespace Anneal.LoopInvV2.IntRangeCanary
open Trusted.MirAst Trusted.MirSemantics

/-- The `iN` value with these bits. -/
def signed (w : IntWidth) (bits : Nat) : Val :=
  .scalar ⟨w, true, BitVec.ofNat 128 bits⟩

/-- `(-2..1).rev()` over `i16` yields `0`, `-1`, and `-2`, and then ends. -/
theorem reversed_range_goes_below_zero :
    let step (hi : Nat) := @intRangeIteratorNextValue lp64Layout
      (.tuple [.tuple [signed .i16 0xFFFE, signed .i16 hi]])
    let rest (item hi : Nat) : Except FaultKind (Val × Val) :=
      .ok (.optionVal (some (signed .i16 item)),
        .tuple [.tuple [signed .i16 0xFFFE, signed .i16 hi]])
    step 1 = rest 0 0 ∧ step 0 = rest 0xFFFF 0xFFFF ∧
      step 0xFFFF = rest 0xFFFE 0xFFFE ∧
      step 0xFFFE = .ok (.optionVal none,
        .tuple [.tuple [signed .i16 0xFFFE, signed .i16 0xFFFE]]) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- On a 16-bit target, the bits `0x8000` are the smallest `isize`, `-32768`. So
a range may start there, and `1..=-32768` is empty. A 64-bit `isize` with these
bits is `32768`, and `1..=32768` starts with `1`. -/
theorem isize_has_the_width_of_the_target :
    let step (layout : TargetLayoutProfile) := @intRangeNextValue layout false
      (.tuple [signed .isize 0x8000, signed .isize 0xFFFF, .bool false])
    step msp430Layout = .ok (.optionVal (some (signed .isize 0x8000)),
        .tuple [signed .isize 0x8001, signed .isize 0xFFFF, .bool false]) ∧
      @intRangeNextValue msp430Layout false
          (.tuple [signed .isize 1, signed .isize 0x8000, .bool false]) =
        .ok (.optionVal none,
          .tuple [signed .isize 1, signed .isize 0x8000, .bool false]) ∧
      @intRangeNextValue lp64Layout false
          (.tuple [signed .isize 1, signed .isize 0x8000, .bool false]) =
        .ok (.optionVal (some (signed .isize 1)),
          .tuple [signed .isize 2, signed .isize 0x8000, .bool false]) :=
  ⟨rfl, rfl, rfl⟩

/-- `next` of `(-1isize..1).rev()` on a 16-bit target writes the new end, two
bytes at offset 2, and leaves the start alone. -/
theorem reversed_step_writes_the_end :
    let isize : MirTy := .int .isize true
    let range := MirTy.struct_ ⟨5, 4, 1, [0, 2]⟩ [isize, isize]
    let rev := MirTy.struct_ ⟨6, 4, 1, [0]⟩ [range]
    let cell (lo hi : List Nat) : MemoryState := {
      nextAllocId := 2
      allocations := [{
        allocId := 1
        alignLog2 := 1
        mutability := .mut
        bytes := (lo ++ hi).map (fun b => .init (UInt8.ofNat b)) }] }
    (match @execCoreContractOpOutcome littleEndian msp430Layout
        (cell [0xFF, 0xFF] [1, 0]) .rangeNext
        [(.ref .mut rev, .ptr ⟨some 1, 0, .isize⟩)] (.option isize) with
      | .ok item m => some (item, m.allocations.map (·.bytes))
      | _ => none) =
      some (.optionVal (some (signed .isize 0)),
        (cell [0xFF, 0xFF] [0, 0]).allocations.map (·.bytes)) :=
  rfl

/-- A `&mut` to a `RangeInclusive` without values for its bounds is undefined
behavior where it is made, also if the flag says that no item is left: it points
to no value of its type. So no program gets to `.rangeNext` with one. That step
reads the whole range, and `core` reads only the flag if it is set. -/
theorem no_reference_to_a_range_without_bounds :
    let made (w : IntWidth) (s : Bool) (width alignLog2 : Nat) (byte : AllocByte) :=
      @refValidInMem littleEndian lp64Layout {
          nextAllocId := 2
          allocations := [{
            allocId := 1, alignLog2, mutability := .mut
            bytes := List.replicate (2 * width) byte ++ [.init 1] ++
              List.replicate (width - 1) .uninit }] }
        .mut (.struct_ ⟨5, 3 * width, alignLog2, [0, width, 2 * width]⟩
          [.int w s, .int w s, .bool]) (.ptr ⟨some 1, 0, .isize⟩)
    made .isize false 8 3 .uninit = .error .undefined ∧
      made .i8 true 1 0 .uninit = .error .undefined ∧ made .i8 true 1 0 (.init 7) = .ok () :=
  ⟨rfl, rfl, rfl⟩

end Anneal.LoopInvV2.IntRangeCanary

end
