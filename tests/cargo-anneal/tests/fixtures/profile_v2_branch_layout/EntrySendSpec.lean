-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntrySweepSpec

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget Trusted.MirAst

def Builders (b : Bool) (p : Program) :=
  let branch := "tree_store::btree_base::BranchBuilder::<'a, 'b>::"
  let leaf := "tree_store::btree_base::LeafBuilder::<'a, 'b>::"
  Path.Named p 35
    "tree_store::btree_base::BranchBuilder::<'_, '_>::push_key::<alloc::borrow::Cow<'_, [u8]>>" ∧
  Path.Named p 73 (stringAppend leaf "push_all_except") ∧
  Path.Named p 160 (stringAppend branch "build_split") ∧
  Path.Named p 161 (if b then
      "tree_store::btree_base::LeafBuilder::<'_, '_>::build_split::<'_, &[u8]>"
    else "tree_store::btree_base::LeafBuilder::<'_, '_>::build_split::<'_, u64>") ∧
  Path.Named p 173 (stringAppend branch "should_split") ∧
  Path.Named p 174 (stringAppend leaf "should_split")

def numberOf (b : Bool) (q : Page) :=
  Event.call (if b then 10 else 5) [writable q] (num q)

def drop (p : Page) := Event.call 15 [writable p] unit

-- The leaf case pushes the separator first. A branch pushes it
-- between the children. Both drop new pages right to left.
def deliver (b : Bool) (m : Merge) (need : Prop) (x : Joined) :=
  let leaf := match m.job with | .leaf .. => true | _ => false
  let test := Event.call (if leaf then 174 else 173) [m.inner] (.test need)
  test :: match x with
    | .one p =>
      [.call (if leaf then 162 else 159) [m.inner] (success (writable p)),
       numberOf b p, Publish.push (p, stale), drop p]
    | .two p k q =>
      let pages := Event.call (if leaf then 161 else 160) [m.inner]
        (success (.fields [writable p, .bytes k, writable q]))
      let sep := pushKey 35 k
      let left := Publish.push (p, stale)
      let right := Publish.push (q, stale)
      if leaf then
        [pages, sep, numberOf b p, left, numberOf b q, right, drop q, drop p]
      else
        [pages, numberOf b p, left, sep, numberOf b q, right, drop q, drop p]

end Direct.Repair
