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
Run the pinned LeafBuilder::push with partially overlapping slices of
one allocation. Check every byte and its provenance. A second push
needs growth. Counter overflow must abort before writing a pair.
-/

namespace RedbPairs

open RedbTb Captured Trusted.MirAst Trusted.MirSemantics

private def key : Val := .slicePtr (ptr 5) 3
private def value : Val := .slicePtr ⟨some 5, 2, .isize⟩ 2

private noncomputable def query (full : Bool) (k v : Nat) : Query :=
  let data := if full then encode ty_0 (.tuple [key, value])
    else List.replicate 32 .uninit
  let owner := encode ty_3 (.tuple [.vec (ptr 4) 1 (if full then 1 else 0),
    .optionVal none, .optionVal none, usizeScalarVal k, usizeScalarVal v,
    .ptr (ptr 2), .ptr (ptr 3)])
  let text := [1, 2, 3, 4].map fun b => AllocByte.init b none
  { args := [.ptr (ptr 1), key, value]
    callerMem := ⟨[⟨1, 3, .mut, owner, true⟩, ⟨2, 3, .mut, List.replicate 24 .uninit, true⟩,
      ⟨3, 3, .mut, List.replicate 48 .uninit, true⟩,
      ⟨4, 3, .mut, data, true⟩, ⟨5, 0, .shared, text, true⟩]⟩ }

private noncomputable def changed : Bool :=
  match run 0 (query false 0 0) 100 with
  | .done (.returned ⟨.unit, mem⟩) =>
    sameAllocations mem.allocations (query true 3 2).callerMem.allocations
  | _ => false

private noncomputable def needsGrowth : Bool :=
  match run 0 (query true 3 2) 100 with
  | .fault .unsupported => true
  | _ => false

private noncomputable def aborts (k v x : Nat) : Bool :=
  match run 0 (query false k v) 100 with
  | .done (.aborted mem) =>
    sameAllocations mem.allocations (query false x v).callerMem.allocations
  | _ => false

example : ValidEntryArgsTb body_0 (query false 0 0) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : ValidEntryArgsTb body_0 (query true 3 2) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : changed = true := by decide +kernel
example : needsGrowth = true := by decide +kernel
example : aborts (2^64 - 2) 0 (2^64 - 2) = true := by decide +kernel
example : aborts 1 (2^64 - 1) 4 = true := by decide +kernel

end RedbPairs
