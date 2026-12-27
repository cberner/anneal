-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryRepairSpec

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget Trusted.MirAst

def Readers (p : Program) :=
  Path.Named p 33
    "tree_store::btree_base::BranchBuilder::<'_, '_>::push_key::<&[u8]>" ∧
  Path.Named p 138
    "tree_store::btree_base::BranchAccessor::<'_, tree_store::page_store::base::PageImpl>::key"

-- The four non-subtree arms share the same branch view and builder.
-- Start from the original child index, page and deletion result.
def Started (b : Bool) (p : Parent) (arg : Data) (next : Resume.Next) :=
  let f := repair b
  Resume.untilCall f (page b p.a :: read b p.a)
    (Resume.borrow f
      (Resume.untilCall f (count p.a :: allocate b p.c p.n) next))
    0 (init (p.source arg))

def key (a : Branch) (i : Nat) (k : Bytes) :=
  Event.call 138 [a.rd, .word i] (present (.bytes k))

def copySlot (p : Parent) (i : Nat) (q : Page) :=
  [slot p.a i q, sum p.a i, Publish.push (p.skip i q)]

def copyKey (p : Parent) (i : Nat) (k : Bytes) :=
  [key p.a i k, pushKey 33 k]

-- Iterate over every child other than the one removed. At the right
-- edge drop the key on its left. Else drop the key on its right.
noncomputable def children (p : Parent) (i : Nat) (xs : List Page) :=
  (exceptAt (copySlot p) p.i i xs).flatten

noncomputable def keys (p : Parent) (i : Nat) (xs : List Bytes) :=
  (exceptAt (copyKey p) p.i i xs).flatten

def finish (p : Parent) (out : Data) :=
  [Event.call 172 [allocator p.c] (.word p.c.pageSize),
   .call 164 [branchBuilder, .word p.c.pageSize] (success out)]

def retire (p : Parent) :=
  [Path.release p.parent p.a.page, close p.c p.parent]

def Dropped (b : Bool) (p : Parent) (u : Reply) :=
  Finished b p.c p.without u ∧
  Started b p gone (Resume.returned (repair b)
    (count p.a :: (children p 0 p.a.ps ++
      count p.a :: count p.a :: (keys p 0 p.kept ++
        (finish p u.arg ++ retire p)))) (success u.arg))

end Direct.Repair
