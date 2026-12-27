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

namespace RedbKeys

open RedbTb Captured Trusted.MirAst Trusted.MirSemantics

-- Exercise BranchBuilder::push_key with the same borrowed key as
-- push_all. Preserve the existing key, including its provenance.
private def key : Val := .slicePtr ⟨some 5, 1, .isize⟩ 3

private noncomputable def query (len total : Nat) : Query :=
  let before := encode ty_2 (.adtVal 0 (.tuple [.slicePtr (ptr 5) 2]))
  let after := if len == 2 then encode ty_2 (.adtVal 0 (.tuple [key]))
    else List.replicate 24 .uninit
  let owner := encode ty_7 (.tuple [.vec (danglingAligned 4) 0 0,
    .vec (ptr 4) 2 (UInt64.ofNat len), usizeScalarVal total, .optionVal none,
    .ptr (ptr 2), .ptr (ptr 3)])
  let text := [1, 2, 3, 4].map fun b => AllocByte.init b none
  { args := [.ptr (ptr 1), key]
    callerMem := ⟨[⟨1, 3, .mut, owner, true⟩,
      ⟨2, 3, .mut, List.replicate 24 .uninit, true⟩,
      ⟨3, 3, .mut, List.replicate 48 .uninit, true⟩,
      ⟨4, 3, .mut, before ++ after, true⟩, ⟨5, 0, .shared, text, true⟩]⟩ }

private noncomputable def changed : Bool :=
  match run 0 (query 1 2) 160 with
  | .done (.returned ⟨.unit, mem⟩) =>
    sameAllocations mem.allocations (query 2 5).callerMem.allocations
  | _ => false

private noncomputable def full : Bool :=
  match run 0 (query 2 5) 160 with
  | .fault .unsupported => true
  | _ => false

private noncomputable def overflow : Bool :=
  let q := query 1 18446744073709551613
  match run 0 q 160 with
  | .done (.aborted mem) =>
    sameAllocations mem.allocations q.callerMem.allocations
  | _ => false

example : ValidEntryArgsTb body_0 (query 1 2) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : changed = true := by decide +kernel
example : full = true := by decide +kernel
example : overflow = true := by decide +kernel

end RedbKeys
