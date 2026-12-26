-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Captured
import Trusted.MirSemantics.Boundary
import RedbTb

/-!
A positioned leaf contains one shared byte Arc, a page number distinct
from the cursor's root, and a position distinct from the leaf length.
The manager and path are unread storage. Check both monomorphizations,
including the abort on an absent leaf and all caller allocations.
-/

namespace RedbCursorGetters

open RedbTb Captured Trusted.MirAst Trusted.MirSemantics

private def number (i : Nat) : Val :=
  .tuple [.scalar ⟨.i32, false, 5⟩, .scalar ⟨.i32, false, BitVec.ofNat 128 i⟩,
    .scalar ⟨.i8, false, 2⟩]

private noncomputable def leaf (present : Bool) : Val :=
  let page := Val.tuple [.tuple [.slicePtr (ptr 2) 1], number 17]
  if present then
    .adtVal 1 (.tuple [.tuple [page, usizeScalarVal 3, usizeScalarVal 8]])
  else .adtVal 0 (.tuple [])

private noncomputable def cursor (ty : MirTy) (present : Bool) : Query :=
  let hint := match ty_9 with
    | .enum e => Val.enumVal e 1
    | _ => Val.unit
  let bytes := encode ty (.tuple [number 7, .tuple [], leaf present, .tuple [], hint,
    .bool false, .unit, .unit])
  let count := encode (.int .isize false) (usizeScalarVal 1)
  let backing := count ++ count ++ [.init 42 none] ++ List.replicate 7 .uninit
  { args := [.ptr (ptr 1)]
    callerMem := ⟨[⟨1, 3, .mut, bytes, true⟩, ⟨2, 3, .mut, backing, true⟩]⟩ }

private noncomputable def check (id : Nat) (ty : MirTy) (present page : Bool) : Bool :=
  let q := cursor ty present
  match run id q 36, present, page with
  | .done (.returned ⟨.tuple [.scalar ⟨.i32, false, r⟩, .scalar ⟨.i32, false, i⟩,
      .scalar ⟨.i8, false, o⟩], mem⟩), true, true =>
    Nat.beq r.toNat 5 && Nat.beq i.toNat 17 && Nat.beq o.toNat 2 &&
      sameAllocations mem.allocations q.callerMem.allocations
  | .done (.returned ⟨.scalar ⟨.isize, false, n⟩, mem⟩), true, false =>
    Nat.beq n.toNat 3 && sameAllocations mem.allocations q.callerMem.allocations
  | .done (.aborted mem), false, _ =>
    sameAllocations mem.allocations q.callerMem.allocations
  | _, _, _ => false

-- Cursor::<&[u8], &[u8]>::page_number
example : ValidEntryArgsTb body_0 (cursor ty_10 true) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : check 0 ty_10 true true = true := by decide +kernel
example : check 0 ty_10 false true = true := by decide +kernel

-- Cursor::<u64, u64>::page_number
example : ValidEntryArgsTb body_1 (cursor ty_16 true) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : check 1 ty_16 true true = true := by decide +kernel
example : check 1 ty_16 false true = true := by decide +kernel

-- Cursor::<&[u8], &[u8]>::position
example : ValidEntryArgsTb body_2 (cursor ty_10 true) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : check 2 ty_10 true false = true := by decide +kernel
example : check 2 ty_10 false false = true := by decide +kernel

-- Cursor::<u64, u64>::position
example : ValidEntryArgsTb body_3 (cursor ty_16 true) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : check 3 ty_16 true false = true := by decide +kernel
example : check 3 ty_16 false false = true := by decide +kernel

end RedbCursorGetters
