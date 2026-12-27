-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryResumeSpec

namespace Direct.CutPath
open Spec Dispatch TreeFlow PlanDelete Trusted.MirAst

def plan (b : Bool) :=
  if b then ByteProgram.body_177 else WordProgram.body_177

def rebuild (b : Bool) :=
  if b then ByteProgram.body_163 else WordProgram.body_163

def erase (b : Bool) :=
  if b then ByteProgram.body_180 else WordProgram.body_180

def eq (b : Bool) := if b then 6 else 1

def Linked (b : Bool) (p : Program) :=
  p.bodies[177]? = some (plan b) ∧ p.bodies[163]? = some (rebuild b) ∧
  p.bodies[180]? = some (erase b) ∧
  Path.Named p (eq b)
    "<tree_store::btree_mutator::LeafDeleteDisposition as core::cmp::PartialEq>::eq" ∧
  Path.Named p 60 "tree_store::btree_base::LeafAccessor::<'a>::entry_ranges" ∧
  Path.Named p 66 "tree_store::btree_base::LeafAccessor::<'a>::value_range" ∧
  Path.Named p 72 "tree_store::btree_base::LeafBuilder::<'a, 'b>::push_all_except_indexes" ∧
  Path.Named p 109 "tree_store::btree_base::leaf_below_merge_threshold" ∧
  Path.Named p 114 "tree_store::btree_base::retained_after_removals" ∧
  Path.Named p 129 "tree_store::page_store::base::PageImpl::to_arc" ∧
  let guard := if b then "tree_store::btree_base::AccessGuard::<'_, &[u8]>::"
    else "tree_store::btree_base::AccessGuard::<'_, u64>::"
  let root := if b then
      "tree_store::btree_mutator::MutateHelper::<'_, '_, &[u8], &[u8]>::"
    else "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u64>::"
  let alloc := "tree_store::page_store::page_manager::PageAllocator::"
  Path.Named p 21 (stringAppend guard "remove_on_drop") ∧
  Path.Named p 22 (stringAppend guard "with_arc_page") ∧
  Path.Named p 24 (stringAppend guard "with_page") ∧
  Path.Named p 163 (stringAppend root "build_leaf_except_indexes") ∧
  Path.Named p 177 (stringAppend root "plan_leaf_delete") ∧
  Path.Named p 166 (stringAppend alloc "free") ∧
  Path.Named p 171 (stringAppend alloc "get_page_mut") ∧
  Path.Named p 179 (stringAppend alloc "uncommitted")

-- Call the retained-index scan even for the last entry. A zero
-- count bypasses the threshold and forces a deletion.
def Planned (b : Bool) (a : Cut) :=
  let args := [helper a.c, a.rd, a.ix]
  let retain := retained a.kept a.bytes
  Trace (plan b) args
    (.call 114 [a.rd, a.ix] retain ::
      if a.kept = 0 then [] else
        [.call (Path.fixed b) [] (width a.c.keyWidth),
         .call (Path.fixed b) [] (width a.c.valueWidth),
         .call 172 [allocator a.c] (.word a.c.pageSize),
         .call 109 (budget a.c a.kept a.bytes ++ [.word a.c.pageSize])
           (below a.c a.kept a.bytes)]) (a.result a.choice)

def Built (b : Bool) (a : Cut) :=
  let body := rebuild b
  let args := [helper a.c, a.rd, .word a.kept, a.ix]
  Resume.borrow body (Resume.returned body
    [.call (Path.fixed b) [] (width a.c.keyWidth),
     .call (Path.fixed b) [] (width a.c.valueWidth),
     .call 69 [allocator a.c, tracking, .word a.kept,
       width a.c.keyWidth, width a.c.valueWidth] leafBuilder,
     .call 72 [leafBuilder, a.rd, a.ix] unit,
     .call 162 [leafBuilder] (success (writable a.q)),
     .call (if b then 10 else 5) [writable a.q] (num a.q),
     .call 15 [writable a.q] unit] (success (num a.q))) 0 (init args)

end Direct.CutPath
