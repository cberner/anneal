-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafPath
public import BranchPath

@[expose] public section

namespace PinnedLookup
open Anneal.Redb Anneal.Redb.LookupPath

/-- Compose the accessors selected from the same redb crate, for
the same target, page format, query and key specialization. A page
service provides an admitted caller image of each tree page. The
path length is fixed by the tree height. Each accessor constructor yields
exactly the object stored at the search receiver. On a hit we run value_range
on the index returned by find_key, using the same caller image. Every
completed observation yields the ordered map's value for this key.

This verifies traversal by the captured accessors. Page fetching,
constructing guards and error propagation in Btree::get_helper are
outside this theorem. -/
theorem lookup_exact (fixed : Bool) (fmt : Layout) (q : Bytes)
    {s : Store} {root : Option PageNo} {xs : List Entry}
    (tree : ValidTree fmt (Search.orderFor fixed) s root xs)
    (images : Supplied fmt s (Search.orderFor fixed) root xs
      (Search.leafMethod fixed fmt q) (Branch.branchMethod fixed fmt q)) :
    ∃ length, Correct fmt s (Search.leafMethod fixed fmt q) (Branch.branchMethod fixed fmt q)
      root length (lookup (Search.orderFor fixed) q xs) :=
  LookupPath.lookup_exact tree (Search.leaf_proof fixed fmt q)
    (Branch.branch_proof fixed fmt q) images

/-- A value is observable precisely when it is the map lookup result. -/
theorem lookup_iff (fixed : Bool) (fmt : Layout) (q : Bytes)
    {s : Store} {root : Option PageNo} {xs : List Entry}
    (tree : ValidTree fmt (Search.orderFor fixed) s root xs)
    (images : Supplied fmt s (Search.orderFor fixed) root xs
      (Search.leafMethod fixed fmt q) (Branch.branchMethod fixed fmt q))
    (out : Option Bytes) :
    (∃ path, Trace Observed fmt s (Search.leafMethod fixed fmt q)
      (Branch.branchMethod fixed fmt q) root path out) ↔
      out = lookup (Search.orderFor fixed) q xs := by
  let ⟨_,proof⟩ := lookup_exact fixed fmt q tree images
  exact proof.result out

/-- The u64 count bound from the BtreeHeader suffices to stay strictly
inside MAX_BTREE_DEPTH (128). This counts the final leaf visit too. It
applies to every observed traversal with the given page images. -/
theorem within_depth (fixed : Bool) (fmt : Layout) (q : Bytes)
    {s : Store} {root : Option PageNo} {xs : List Entry}
    (tree : ValidTree fmt (Search.orderFor fixed) s root xs)
    (images : Supplied fmt s (Search.orderFor fixed) root xs
      (Search.leafMethod fixed fmt q) (Branch.branchMethod fixed fmt q))
    (count : xs.length < 18446744073709551616)
    {path : List PageNo} {out : Option Bytes}
    (trace : Trace Observed fmt s (Search.leafMethod fixed fmt q)
      (Branch.branchMethod fixed fmt q) root path out) :
    path.length < 128 ∧ out = lookup (Search.orderFor fixed) q xs := by
  let ⟨_,proof,bound⟩ := LookupPath.lookup_length tree (Search.leaf_proof fixed fmt q)
    (Branch.branch_proof fixed fmt q) images
  let ⟨result,eq⟩ := proof.unique trace
  rw [eq]
  exact ⟨Nat.lt_of_le_of_lt (bound count) (by decide),result⟩

end PinnedLookup
