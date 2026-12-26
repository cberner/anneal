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
Reduced page selection in the shape used by Btree::get_helper.
The root and descended page wrappers have distinct addresses but
share their Arc allocation. Selection must borrow the right wrapper
without touching either reference count. Moving into and through
Some must preserve the payload without cloning it.
-/

namespace PageFallback
open RedbTb Captured Trusted.MirAst Trusted.MirSemantics

private noncomputable def page (index : Nat) : Val :=
  .tuple [.tuple [.slicePtr (ptr 2) 1], usizeScalarVal index]

private noncomputable def opt (present : Bool) : Val :=
  if present then .adtVal 1 (.tuple [page 17]) else .adtVal 0 (.tuple [])

private noncomputable def arc (refs : Nat) : Allocation :=
  let count := fun n => encode (.int .isize false) (usizeScalarVal n)
  let data := [.init 42 none] ++ List.replicate 7 .uninit
  ⟨2, 3, .mut, count refs ++ count 1 ++ data, true⟩

private noncomputable def input (present : Bool) (refs : Nat) : Query :=
  match body_0.locals with
  | _ :: .ref .shared t :: .ref .shared root :: _ =>
    { args := [.ptr (ptr 1), .ptr (ptr 3)]
      callerMem := ⟨[⟨1, 3, .mut, encode t (opt present), true⟩,
        arc refs, ⟨3, 3, .mut, encode root (page 7), true⟩]⟩ }
  | _ => ⟨[], ⟨[]⟩⟩

private noncomputable def pick (present : Bool) : Bool :=
  let q := input present (if present then 2 else 1)
  match run 0 q 30 with
  | .done (.returned ⟨.ptr p, m⟩) =>
    p.allocId == some (if present then 1 else 3) && p.offsetBytes == 0 &&
      IntWidth.beq p.width .isize && sameAllocations m.allocations q.callerMem.allocations
  | _ => false

private noncomputable def moveArg (wrap present : Bool) : Query :=
  { args := [if wrap then page 17 else opt present]
    callerMem := ⟨[arc 1]⟩ }

private noncomputable def moveOk (wrap present : Bool) : Bool :=
  let q := moveArg wrap present
  match run (if wrap then 1 else 2) q 16 with
  | .done (.returned ⟨.adtVal 0 (.tuple []), m⟩) =>
    !present && sameAllocations m.allocations q.callerMem.allocations
  | .done (.returned ⟨.adtVal 1 (.tuple [.tuple [.tuple [.slicePtr p len],
      .scalar ⟨.isize, false, n⟩]]), m⟩) =>
    present && p.allocId == some 2 && p.offsetBytes == 0 &&
      IntWidth.beq p.width .isize && len == 1 && Nat.beq n.toNat 17 &&
      sameAllocations m.allocations q.callerMem.allocations
  | _ => false

example : ValidEntryArgsTb body_0 (input true 2) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : ValidEntryArgsTb body_0 (input false 1) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : ¬ ValidEntryArgsTb body_0 (input true 0) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : pick true = true := by decide +kernel
example : pick false = true := by decide +kernel

example : ValidEntryArgsTb body_1 (moveArg true true) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : ValidEntryArgsTb body_2 (moveArg false true) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : moveOk true true = true := by decide +kernel
example : moveOk false true = true := by decide +kernel
example : moveOk false false = true := by decide +kernel

end PageFallback
