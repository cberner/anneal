-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EraseCalcSpec
import EditExecSpec

namespace BulkInput
open Trusted.MirAst Trusted.MirSemantics Spec EraseMir

-- In-place batch removal borrows a separate, aligned slice of indices.
-- Use 64-bit little-endian words, as in the selected x86_64 build.
noncomputable def words (ids : List Nat) : Bytes := ids.flatMap (little 8)

def indexSlice (ids : List Nat) : Val :=
  .slicePtr ⟨some 3, 0, .isize⟩ (UInt64.ofNat ids.length)

noncomputable def memory (page : Bytes) (bs : List AllocByte) (ids : List Nat) :=
  LeafInput.memory page bs [⟨3, 3, .shared, PageInput.storage (words ids), true⟩]

noncomputable def query (page : Bytes) (bs : List AllocByte) (ids : List Nat) : Query :=
  ⟨[.ptr LeafInput.builder, indexSlice ids], memory page bs ids⟩

def Admitted (c : Config) (page : Bytes) (ids : List Nat) :=
  (∃ b, Trusted.MirSemantics.getElem? program.bodies 1 = some b ∧
    b.identity =
      "rust-path-v1::tree_store::btree_base::LeafMutator::<'b>::remove_indices" ∧
    BodyStaticAdmittedTb program b = true ∧
    ∃ bs, EditExec.Encoded c.keyWidth c.valueWidth page bs ∧
      ValidEntryArgsTb b (query page bs ids)) ∧
  (∃ b, Trusted.MirSemantics.getElem? program.bodies 16 = some b ∧
    b.identity =
      "rust-path-v1::tree_store::btree_base::LeafMutator::<'b>::update_removed_indices" ∧
    BodyStaticAdmittedTb program b = true)

end BulkInput
