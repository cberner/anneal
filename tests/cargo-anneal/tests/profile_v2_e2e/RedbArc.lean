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
Concrete regression on the real c64caaa PageImpl::memory body selected
by captures_pinned_redb_branch_accessors. The caller holds a live Arc
with a one-byte payload, another strong reference and uninitialized
alignment padding. This simulation covers a single concrete call.
-/

namespace RedbArc

open RedbTb Trusted.MirAst Trusted.MirSemantics

private noncomputable def page : Allocation :=
  let handle := encode Captured.ty_0 (.tuple [.slicePtr (ptr 2) 1])
  { allocId := 1, alignLog2 := 3, mutability := .mut,
    bytes := handle ++ List.replicate 16 (.init 0 none) }

private noncomputable def inner : Allocation :=
  let count := fun n => encode (.int .isize false) (usizeScalarVal n)
  { allocId := 2, alignLog2 := 3, mutability := .mut,
    bytes := count 2 ++ count 1 ++ [.init 42 none] ++ List.replicate 7 .uninit }

private noncomputable def query : Query :=
  { args := [.ptr (ptr 1)], callerMem := ⟨[page, inner]⟩ }

example : ValidEntryArgsTb Captured.body_12 query := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example :
    (match run 12 query 8 with
     | .done (.returned ⟨.slicePtr ⟨some 2, 16, .isize⟩ 1, ⟨[a, b]⟩⟩) =>
       same page a && same inner b
     | _ => false) = true :=
  by decide +kernel

end RedbArc
