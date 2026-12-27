-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ServiceRun

namespace SequentialPairs
open Trusted.MirAst Trusted.MirSemantics ServiceRun Captured

private def key : Val := .slicePtr ⟨some 3, 1, .isize⟩ 2
private def value : Val := .slicePtr (ptr 4) 3

-- The second key aliases one byte of the first key. Both are shared.
-- The values use a second allocation. Only initialized slots carry
-- loans, so the last slot starts as uninitialized spare capacity.
private noncomputable def leaf (write full : Bool) (k v : Nat) : Query :=
  let keys := if full then 4 else 2
  let values := if full then 4 else 1
  let parent := encode (if write then ty_3 else ty_5) (.tuple [
    .vec (ptr 2) 2 (if full then 2 else 1), .optionVal none, .optionVal none,
    usizeScalarVal keys, usizeScalarVal values,
    if write then .tuple [] else .ptr (ptr 7), .tuple []])
  let first := encode ty_0 (.tuple [.slicePtr (ptr k) 2, .slicePtr (ptr v) 1])
  let last := if full then encode ty_0 (.tuple [key, value])
    else List.replicate 32 .uninit
  let bytes := [1, 2, 3].map fun b => AllocByte.init b none
  { args := .ptr (ptr 1) :: if write then [key, value] else []
    callerMem := ⟨[⟨1, 3, .mut, parent, true⟩,
      ⟨2, 3, .mut, first ++ last, true⟩,
      ⟨3, 0, .shared, bytes, true⟩, ⟨4, 0, .shared, bytes, true⟩, service]⟩ }

private noncomputable def input := leaf true false 3 4
private noncomputable def both := leaf false true 3 4

example : ValidEntryArgsV2 body_0 input := by
  unfold ValidEntryArgsV2
  decide +kernel

example : ¬ValidEntryArgsV2 body_0 (leaf true false 99 4) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : ¬ValidEntryArgsV2 body_0 (leaf true false 3 99) := by
  unfold ValidEntryArgsV2
  decide +kernel

example : call 0 input 64 = result (leaf true true 3 4) .unit := by
  redb_kernel_refl

-- Two pairs require 4 + 16 + 8 bytes. A single pair occupies 15
-- bytes and remains unsplit even when it exceeds the supplied size.
example : call 1 both 28 = result both (.bool false) := by redb_kernel_refl

example : call 1 both 27 = result both (.bool true) := by redb_kernel_refl

example : call 1 (leaf false false 3 4) 14 =
    result (leaf false false 3 4) (.bool false) := by redb_kernel_refl

end SequentialPairs
