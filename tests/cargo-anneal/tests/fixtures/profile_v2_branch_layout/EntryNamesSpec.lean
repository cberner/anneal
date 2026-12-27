-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryCodeSpec

namespace Direct.Calls
open Trusted.MirAst

-- The driver numbers the two programs independently. Bind every
-- direct call to the selected implementation. A change in a path,
-- index or callee kind invalidates the binding.
def links (bytes : Bool) : List (Nat × Target × String) :=
  [
    (if bytes then 5 else 0, .release,
     if bytes then
       "<tree_store::btree_base::AccessGuardMutInPlace<'_, &[u8]> as core::ops::drop::Drop>::drop"
     else
       "<tree_store::btree_base::AccessGuardMutInPlace<'_, u64> as core::ops::drop::Drop>::drop"),
    (if bytes then 10 else 5, .number,
     "<tree_store::page_store::base::PageMut<'_> as tree_store::page_store::base::Page>::get_page_number"),
    (if bytes then 11 else 6, .writtenMemory,
     "<tree_store::page_store::base::PageMut<'_> as tree_store::page_store::base::Page>::memory"),
    (if bytes then 4 else 10, .width,
     if bytes then
       "<&[u8] as types::Value>::fixed_width"
     else
       "<u64 as types::Value>::fixed_width"),
    (14, .release,
     "drop-glue::<tree_store::page_store::base::PageImpl>"),
    (15, .release,
     "drop-glue::<tree_store::page_store::base::PageMut>"),
    (20, .release,
     "snapshot::<alloc::sync::Arc<[u8]>>::drop"),
    (25, .writableGuard,
     if bytes then
       "tree_store::btree_base::AccessGuardMutInPlace::<'_, &[u8]>::new"
     else
       "tree_store::btree_base::AccessGuardMutInPlace::<'_, u64>::new"),
    (34, .pushKey,
     "tree_store::btree_base::BranchBuilder::<'_, '_>::push_key::<&alloc::vec::Vec<u8>>"),
    (38, .newBranch,
     "tree_store::btree_base::BranchBuilder::<'a, 'b>::new"),
    (39, .pushChild,
     "tree_store::btree_base::BranchBuilder::<'a, 'b>::push_child"),
    (44, .newRoot,
     "tree_store::btree_base::BtreeHeader::new"),
    (49, .newLeafView,
     "tree_store::btree_base::LeafAccessor::<'a>::new"),
    (65, .firstValue,
     "tree_store::btree_base::LeafAccessor::<'a>::offset_of_first_value"),
    (69, .newLeaf,
     "tree_store::btree_base::LeafBuilder::<'a, 'b>::new"),
    (70, .pushPair,
     "tree_store::btree_base::LeafBuilder::<'a, 'b>::push"),
    (131, .release,
     if bytes then
       "<tree_store::btree_base::AccessGuard<'_, &[u8]> as core::ops::drop::Drop>::drop"
     else
       "<tree_store::btree_base::AccessGuard<'_, u64> as core::ops::drop::Drop>::drop"),
    (159, .buildBranch,
     "tree_store::btree_base::BranchBuilder::<'a, 'b>::build"),
    (162, .buildLeaf,
     "tree_store::btree_base::LeafBuilder::<'a, 'b>::build"),
    (165, .finish,
     if bytes then
       "tree_store::btree_mutator::MutateHelper::<'_, '_, &[u8], &[u8]>::finish_deletion"
     else
       "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u64>::finish_deletion"),
    (170, .getPage,
     "tree_store::page_store::page_manager::PageAllocator::get_page"),
    (183, .descendInsert,
     if bytes then
       "tree_store::btree_mutator::MutateHelper::<'_, '_, &[u8], &[u8]>::insert_helper"
     else
       "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u64>::insert_helper"),
    (191, .descendDelete,
     if bytes then
       "tree_store::btree_mutator::MutateHelper::<'_, '_, &[u8], &[u8]>::delete_helper"
     else
       "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u64>::delete_helper")]

-- These are the only external bodies in either entry program, in
-- program order. Assume the following refinement of Backend.Contract
-- in EntryCheckSpec for a successful, isolated transaction.
--
-- * get_page reads the current bytes for the requested number when
--   there is no outstanding writer.
--   get_page_mut grants exclusive access to the same page. Hints
--   do not change the result. Both number getters and both memory
--   methods report that lease's identity and full extent. memory_mut
--   lends the same bytes exclusively to the writer.
-- * get_page_size supplies the base size in the configuration.
--   allocate reserves the full requested extent, disjoint from every
--   live page. Its initial bytes are arbitrary. The tracker records
--   that grant. uncommitted tests transaction ownership.
-- * free retires the indicated page. free_if_uncommitted does so
--   immediately exactly when owned. Otherwise the caller queues the
--   page for release. The log records logical retirement. The store
--   must keep outstanding leases valid and defer physical reuse.
-- * PageImpl::clone, to_arc and snapshot clone each retain one owner
--   of the same image. Snapshot bytes borrows it unchanged. Each drop
--   consumes one owner at the original, unobserved address with
--   exclusive access and no surviving aliases to the dropped value.
--   The service handles user drop, field glue, cache writes, tracker
--   effects, allocation and reference counts. Unrelated bytes and
--   other live owners are preserved. A writable lease publishes its
--   final image on drop. Assume the cache follows Flush, including
--   retirement of the old branch before a patched copy is released.
--
-- All operations have valid inputs and finish without interference,
-- panic, counter overflow or unmodeled observable effects. Neither
-- the adapter nor the page log verifies their implementations.
def services : List String :=
  [
    "<tree_store::page_store::base::PageImpl as core::clone::Clone>::clone",
    "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::get_page_number",
    "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::memory",
    "<tree_store::page_store::base::PageMut<'_> as tree_store::page_store::base::Page>::get_page_number",
    "<tree_store::page_store::base::PageMut<'_> as tree_store::page_store::base::Page>::memory",
    "drop-glue::<tree_store::page_store::base::PageImpl>",
    "drop-glue::<tree_store::page_store::base::PageMut>",
    "snapshot::<alloc::sync::Arc<[u8]>>::bytes",
    "snapshot::<alloc::sync::Arc<[u8]>>::clone",
    "snapshot::<alloc::sync::Arc<[u8]>>::drop",
    "tree_store::page_store::base::PageImpl::to_arc",
    "tree_store::page_store::base::PageMut::<'_>::memory_mut",
    "tree_store::page_store::page_manager::PageAllocator::allocate",
    "tree_store::page_store::page_manager::PageAllocator::free",
    "tree_store::page_store::page_manager::PageAllocator::free_if_uncommitted",
    "tree_store::page_store::page_manager::PageAllocator::get_page",
    "tree_store::page_store::page_manager::PageAllocator::get_page_mut",
    "tree_store::page_store::page_manager::PageAllocator::get_page_size",
    "tree_store::page_store::page_manager::PageAllocator::uncommitted"]

def External (p : Program) :=
  ((p.bodies.filter (fun b => b.isExternal)).map (fun b => b.identity)) =
    services.map (fun path => stringAppend "rust-path-v1::" path)

def Aligned (p : Program) : List (Nat × Target × String) → Prop
  | [] => True
  | (id, _, path) :: xs =>
    (p.bodies[id]?).map (fun b => b.identity) =
      some (stringAppend "rust-path-v1::" path) ∧ Aligned p xs

def lookup (id : Nat) : List (Nat × Target × String) → Option Target
  | [] => none
  | (i, target, _) :: xs =>
    if Nat.beq i id then some target else lookup id xs

end Direct.Calls
