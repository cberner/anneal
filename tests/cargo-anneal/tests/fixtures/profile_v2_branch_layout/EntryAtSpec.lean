-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntrySpliceSpec

namespace Direct.AtLeaf
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.LeafCall PlanDelete
open Trusted.MirAst

def space (byte : Bool) :=
  if byte then ByteProgram.body_122 else WordProgram.body_122

-- Remaining insertion callees, beyond the shared entry, deletion
-- and branch-repair checks. Check the closure body itself as well.
def Linked (b : Bool) (p : Trusted.MirAst.Program) :=
  let root := if b then
      "tree_store::btree_mutator::MutateHelper::<'_, '_, &[u8], &[u8]>::"
    else "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u64>::"
  let guard := if b then "tree_store::btree_base::AccessGuard::<'_, &[u8]>::"
    else "tree_store::btree_base::AccessGuard::<'_, u64>::"
  let leaf := "tree_store::btree_base::LeafAccessor::<'a>::"
  let edit := "tree_store::btree_base::LeafMutator::<'b>::"
  let check := "tree_store::btree_base::LeafMutator::<'_>::"
  let page := "::<tree_store::page_store::base::PageImpl>"
  p.bodies[122]? = some (space b) ∧
  Path.Named p 23 (stringAppend guard "with_owned_value") ∧
  Path.Named p 45 "tree_store::btree_base::EntryAccessor::<'a>::key" ∧
  Path.Named p 47 "tree_store::btree_base::EntryAccessor::<'a>::value" ∧
  Path.Named p 59 (stringAppend leaf "entry") ∧
  Path.Named p 61 (stringAppend leaf "last_entry") ∧
  Path.Named p 63 (stringAppend leaf "length_of_pairs") ∧
  Path.Named p 64 (stringAppend leaf "offset_of_value") ∧
  Path.Named p 74 (stringAppend check
    (stringAppend "sufficient_insert_inplace_space" page)) ∧
  Path.Named p 76 (stringAppend check
    (stringAppend "sufficient_replace_inplace_space" page)) ∧
  Path.Named p 79 (stringAppend edit "new") ∧
  Path.Named p 85 (stringAppend edit "insert") ∧
  Path.Named p 87 (stringAppend edit "replace") ∧
  Path.Named p 107 (if b then "tree_store::btree_base::branch_separator::<&[u8]>"
    else "tree_store::btree_base::branch_separator::<u64>") ∧
  Path.Named p 111 "tree_store::btree_base::leaf_split_required" ∧
  Path.Named p 122 (stringAppend root "insert_helper::{closure#0}") ∧
  Path.Named p 158 "tree_store::page_store::page_manager::PageAllocator::allocate"

def args (a : Source) (x : Slot) :=
  [Data.fields [boolean x.found, old a, .word x.i, .bytes a.v, .bytes a.k]]

def widths (byte : Bool) (a : Source) :=
  [Event.call (Path.fixed byte) [] (width a.c.keyWidth),
    .call (Path.fixed byte) [] (width a.c.valueWidth)]

def Closure (b : Bool) (a : Source) (x : Slot) :=
  let params := [old a, Data.word x.i, width a.c.keyWidth, width a.c.valueWidth]
  let out := Data.test (x.Permission a)
  let query := if x.found then Event.call 76 (params ++ [.bytes a.v]) out
    else Event.call 74 (params ++ [.bytes a.k, .bytes a.v]) out
  Trace (space b) (args a x) (widths b a ++ [query]) out

def saved (a : Source) (x : Slot) := Path.leafSaved a x.i x.found x.right
def init (a : Source) (x : Slot) := Dispatch.pack (saved a x)
def number (b : Bool) (a : Source) :=
  Event.call (Path.number b) [old a] (num a.p)

-- Only the transaction's own page may trigger the space closure.
-- The closure reads all five captures, including the found flag.
def Allowed (b : Bool) (a : Source) (x : Slot) (pc : Nat) :=
  let first := [number b a, .call 179 [allocator a.c, num a.p] (boolean x.own)]
  let check := if x.own then [Event.call 122 (args a x) (.test (x.Permission a))]
    else []
  (x.own = true → Closure b a x) ∧
    Before (Path.insert b) pc 0 (saved a x) 49 (init a x) (first ++ check)

end Direct.AtLeaf
