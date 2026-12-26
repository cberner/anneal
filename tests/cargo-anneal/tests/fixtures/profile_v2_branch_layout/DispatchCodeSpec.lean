-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BuildMir
import SplitMir

namespace Dispatch
open BuildMir Trusted.MirAst

def named (i : Nat) (b : Body) (name : String) :=
  program.bodies[i]? = some b ∧ b.identity = stringAppend "rust-path-v1::" name

def splitName (i : Nat) (b : Body) (name : String) :=
  SplitMir.program.bodies[i]? = some b ∧
    b.identity = stringAppend "rust-path-v1::" name

-- Identify every target of a successful caller path, including methods
-- with the same short name and both destructor calls.
def Builders : Prop :=
  program.pointerWidthBits = 64 ∧
  named 0 body_0
    "tree_store::btree_base::LeafBuilder::<'a, 'b>::build" ∧
  named 1 body_1
    "tree_store::btree_base::BranchBuilder::<'a, 'b>::build" ∧
  named 2 body_2
    "tree_store::btree_base::BranchBuilder::<'a, 'b>::build_split" ∧
  named 3 body_3
    "tree_store::btree_base::LeafBuilder::<'a, 'b>::required_bytes" ∧
  named 4 body_4
    "tree_store::page_store::page_manager::PageAllocator::allocate" ∧
  named 5 body_5
    "tree_store::btree_base::RawLeafBuilder::<'a>::new" ∧
  named 6 body_6
    "tree_store::btree_base::RawLeafBuilder::<'a>::append" ∧
  named 7 body_7
    "<tree_store::btree_base::RawLeafBuilder<'_> as core::ops::drop::Drop>::drop" ∧
  named 8 body_8
    "tree_store::page_store::base::PageMut::<'_>::memory_mut" ∧
  named 9 body_9
    "tree_store::btree_base::RawBranchBuilder::<'b>::required_bytes" ∧
  named 10 body_10
    "tree_store::btree_base::RawBranchBuilder::<'b>::new" ∧
  named 11 body_11
    "tree_store::btree_base::RawBranchBuilder::<'b>::write_first_page" ∧
  named 12 body_12
    "<tree_store::btree_base::RawBranchBuilder<'_> as core::ops::drop::Drop>::drop" ∧
  named 13 body_13
    "tree_store::btree_base::RawBranchBuilder::<'b>::write_nth_key" ∧
  named 14 body_14
    "tree_store::btree_base::BranchBuilder::<'a, 'b>::build_split::{closure#0}" ∧
  named 17 body_17
    "tree_store::btree_base::RawLeafBuilder::<'a>::required_bytes" ∧
  named 22 body_22
    "tree_store::page_store::cached_file::WritablePage::mem_mut" ∧
  named 23 body_23
    "tree_store::page_store::base::PageNumber::serialized_size" ∧
  SplitMir.program.pointerWidthBits = 64 ∧
  splitName 0 SplitMir.body_0
    "tree_store::btree_base::LeafBuilder::<'_, '_>::build_split::<'_, u64>" ∧
  splitName 1 SplitMir.body_1
    "tree_store::btree_base::LeafBuilder::<'a, 'b>::required_bytes" ∧
  splitName 2 SplitMir.body_2
    "tree_store::page_store::page_manager::PageAllocator::allocate" ∧
  splitName 3 SplitMir.body_3
    "tree_store::btree_base::RawLeafBuilder::<'a>::new" ∧
  splitName 4 SplitMir.body_4
    "<tree_store::btree_base::RawLeafBuilder<'_> as core::ops::drop::Drop>::drop" ∧
  splitName 5 SplitMir.body_5
    "tree_store::btree_base::RawLeafBuilder::<'a>::append" ∧
  splitName 6 SplitMir.body_6
    "tree_store::page_store::base::PageMut::<'_>::memory_mut" ∧
  splitName 9 SplitMir.body_9
    "tree_store::btree_base::RawLeafBuilder::<'a>::required_bytes" ∧
  splitName 14 SplitMir.body_14
    "tree_store::page_store::cached_file::WritablePage::mem_mut" ∧
  splitName 15 SplitMir.body_15
    "tree_store::btree_base::branch_separator::<u64>"

end Dispatch
