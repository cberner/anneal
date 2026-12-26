-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import RedbTb

/-!
Pinned c64caaa branch_separator::<&[u8]> with debug assertions off.
Check the variant, allocation, offset and length of the result after
calling the real predicate, and compare the full returned memory.
-/

namespace RedbSeparator

open RedbTb Trusted.MirAst Trusted.MirSemantics

private def bytes (id : Nat) (values : List UInt8) : Allocation :=
  { allocId := id, alignLog2 := 0, mutability := .shared,
    bytes := values.map (fun x => .init x none) }

private def key (id : Nat) (xs : List UInt8) :=
  Val.slicePtr ⟨some id, 1, .isize⟩ (UInt64.ofNat xs.length)

private def query (xs ys : List UInt8) : Query :=
  { args := [key 1 xs, key 2 ys],
    callerMem := ⟨[bytes 1 (42 :: xs), bytes 2 (11 :: ys)]⟩ }

private noncomputable def borrowed (xs ys : List UInt8) (id len : Nat) : Bool :=
  let q := query xs ys
  match run 0 q 300 with
  | .done (.returned ⟨.adtVal 0 (.tuple [.slicePtr ⟨some aid, 1, .isize⟩ n]), m⟩) =>
    Nat.beq aid id && Nat.beq n.toNat len &&
      sameAllocations m.allocations q.callerMem.allocations
  | _ => false

example : ValidEntryArgsTb Captured.body_0 (query [4, 9, 0] [4, 10, 1, 2]) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

-- One equal pair, then a mismatch. Borrow the two-byte prefix on the right.
example : borrowed [4, 9, 0] [4, 10, 1, 2] 2 2 = true := by decide +kernel

-- Truncating the right key would not save space over the left one.
example : borrowed [4, 9] [4, 10, 1] 1 2 = true := by decide +kernel

-- Exhaustion, including the empty left key, always returns the left view.
example : borrowed [4] [4, 10] 1 1 = true := by decide +kernel
example : borrowed [] [4, 10] 1 0 = true := by decide +kernel

end RedbSeparator
