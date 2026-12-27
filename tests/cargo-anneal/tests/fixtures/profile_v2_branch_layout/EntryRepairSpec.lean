-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryRootSpec

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.RemovePath TreeFlow.Repair
open PageLog PlanDelete BuilderBudget Trusted.MirAst

def finalize (b : Bool) :=
  if b then ByteProgram.body_164 else WordProgram.body_164

def redirect (b : Bool) :=
  if b then ByteProgram.body_188 else WordProgram.body_188

def repair (b : Bool) :=
  if b then ByteProgram.body_189 else WordProgram.body_189

def Linked (b : Bool) (p : Program) :=
  p.bodies[164]? = some (finalize b) ∧
  p.bodies[188]? = some (redirect b) ∧ p.bodies[189]? = some (repair b) ∧
  let builder := "tree_store::btree_base::BranchBuilder::<'a, 'b>::"
  let mutator := "tree_store::btree_base::BranchMutator::<'b>::"
  let root := if b then
      "tree_store::btree_mutator::MutateHelper::<'_, '_, &[u8], &[u8]>::"
    else "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u64>::"
  Path.Named p 37 (stringAppend builder "into_parts") ∧
  Path.Named p 40 (stringAppend builder "replace_child") ∧
  Path.Named p 41 (stringAppend builder "to_single_child") ∧
  Path.Named p 150 (stringAppend builder "required_bytes") ∧
  Path.Named p 42 (stringAppend mutator "new") ∧
  Path.Named p 155 (stringAppend mutator "write_child_page") ∧
  Path.Named p 130 "tree_store::page_store::base::PageMut::<'_>::memory_mut" ∧
  Path.Named p 134
    "tree_store::btree_base::BranchAccessor::<'_, tree_store::page_store::base::PageImpl>::child_page" ∧
  Path.Named p 146
    "tree_store::btree_base::BranchBuilder::<'_, '_>::push_all::<tree_store::page_store::base::PageImpl>" ∧
  Path.Named p 164 (stringAppend root "finalize_branch_builder") ∧
  Path.Named p 169 (stringAppend root "conditional_free") ∧
  Path.Named p 188 (stringAppend root "replace_branch_child")

def builder (b : Bool) (q : Page) :=
  [Event.call 159 [branchBuilder] (success (writable q)),
    .call (if b then 10 else 5) [writable q] (num q),
    .call 15 [writable q] unit]

-- The first test recognizes a lone child. Only a multi-child
-- branch can reach the one-third test and issue a build request.
def Finished (b : Bool) (c : Config) (a : Parts) (r : Reply) :=
  let run := fun calls => Trace (finalize b) [branchBuilder, .word c.pageSize]
    calls (success r.arg)
  let size := [Event.call 41 [branchBuilder] absent,
    .call 150 [branchBuilder] (.word (a.size c))]
  match r with
  | .child x => run [.call 41 [branchBuilder] (present (entryChild x))]
  | .branch _ =>
    run (size ++ [Event.call 37 [branchBuilder] (.fields [a.childrenArg, a.keysArg])])
  | .tree q => run (size ++ builder b q)
  | _ => False

def read (b : Bool) (a : Branch) :=
  [Event.call (Path.fixed b) [] (width a.c.keyWidth),
   .call 26 [a.old, width a.c.keyWidth] a.rd]

def page (b : Bool) (a : Branch) :=
  Event.call (Path.number b) [a.old] (num a.p)

def slot (a : Branch) (i : Nat) (p : Page) :=
  Event.call 134 [a.rd, .word i] (present (num p))

def sum (a : Branch) (i : Nat) :=
  Event.call 29 [a.rd, .word i] (present (.word (a.sum i).toNat))

def count (a : Branch) := Event.call 28 [a.rd] (.word a.ps.length)

def allocate (b : Bool) (c : Config) (n : Nat) :=
  [Event.call (Path.fixed b) [] (width c.keyWidth),
    .call 38 [allocator c, tracking, .word n, width c.keyWidth] branchBuilder]

def compare (b : Bool) (r : Redirect) :=
  read b r.a ++ [page b r.a, slot r.a r.i r.before, sum r.a r.i,
    .call (if b then 12 else 7) [num r.child, num r.before]
      (.test (r.child = r.before))]

def permit (a : Branch) (own : Bool) :=
  Event.call 179 [allocator a.c, num a.p] (boolean own)

def change (a : Branch) (i : Nat) (q : Page) :=
  let v := Data.fields [.page a.page]
  [Path.release a.p a.page,
   .call 171 [allocator a.c, num a.p] (success (writable a.p)),
   .call 130 [writable a.p] (.page a.page), .call 42 [.page a.page] v,
   .call 155 [v, .word i, num q, .word 999] unit, .call 15 [writable a.p] unit]

def copy (b : Bool) (r : Redirect) :=
  count r.a :: (allocate b r.a.c r.a.ps.length ++
    [.call 146 [branchBuilder, r.a.rd] unit,
     .call 40 [branchBuilder, .word r.i, num r.child, .word 999] unit] ++
    builder b r.q ++ [Path.release r.a.p r.a.page])

-- replace_branch_child skips a write only if both the page number
-- and the checksum already match. A copied page requires a new grant.
def Replace (b : Bool) (r : Redirect) (own : Bool) :=
  let out := success (r.answer own)
  let body := redirect b
  let drop := Path.release r.a.p r.a.page
  if r.same then Trace body r.args (compare b r ++ [drop]) out
  else if own then
    Trace body r.args
      (compare b r ++ permit r.a own :: change r.a r.i r.child) out
  else
    Resume.untilCall body (compare b r ++ [permit r.a own])
      (Resume.borrow body (Resume.returned body (copy b r) out)) 0 (init r.args)

def close (c : Config) (p : Page) :=
  Event.call 169 [helper c, num p] unit

-- A replacement also passes the copied flag to the controller. Only
-- that flag authorizes conditional_free on the old page.
def Updated (b : Bool) (r : Redirect) (own : Bool) :=
  let p : Parent := ⟨r.a, r.i⟩
  Replace b r own ∧
    Trace (repair b) (p.source (subtree r.child))
      ([page b r.a, .call 188 r.args (success (r.answer own))] ++
        if r.copied own then [close r.a.c r.a.p] else [])
      (success (subtree (r.returned own)))

end Direct.Repair
