-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryPathSpec

namespace Direct.Path
open Trusted.MirAst Spec Dispatch TreeFlow TreeFlow.Grow PlanDelete

def insert (byte : Bool) :=
  if byte then ByteProgram.body_183 else WordProgram.body_183

def leafSaved (a : Source) (i : Nat) (found right : Bool) :=
  [(1, helper a.c), (2, LeafCall.old a), (3, .word a.sum.toNat),
    (4, .bytes a.k), (5, .bytes a.v), (6, boolean right),
    (13, LeafCall.rd a), (19, .word i), (20, boolean found),
    (912, boolean true)]

-- The regular and single-large-value paths resume in different blocks.
-- Keep the actual reader, slot and hit flag of the chosen path.
def Leaf (byte : Bool) (a : Source) (i : Nat) (found right : Bool) :=
  let extras := if found then [] else
    [Event.call 172 [allocator a.c] (.word a.c.pageSize),
     .call 108 [LeafCall.rd a, .word a.c.pageSize] (.test (LeafCall.large a))]
  let calls := Event.call (memory byte) [LeafCall.old a] (.page a.page) ::
    openLeaf byte a.c a.p a.page a.k i found ++ extras
  let inputs := leafSaved a i found right
  ∃ pc, ((found = false ∧ LeafCall.large a ∧ pc = 14) ∨
    ((found = true ∨ ¬LeafCall.large a) ∧ pc = 49)) ∧
    Before (insert byte) pc 0 inputs 0 (init (a.call right)) calls

def saved (l : Lift.Layer) (r : Result) : List (Nat × Data) :=
  [(1, helper l.c), (2, l.a.old), (3, .word l.sum.toNat),
    (590, l.a.rd), (594, .word l.i), (595, num l.child),
    (599, .word (l.a.sum l.i).toNat), (603, r.arg), (912, boolean true)]

def gate (l : Lift.Layer) (r : Result) (pc : Nat) :=
  match r.sibling with
  | some _ => pc = 362
  | none => (l.Same r ∧ pc = 317) ∨ (¬l.Same r ∧ pc = 324)

def compare (byte : Bool) (l : Lift.Layer) (r : Result) : List Event :=
  match r.sibling with
  | some _ => []
  | none => [.call (if byte then 12 else 7) [num r.left.1, num l.child]
      (.test (r.left.1 = l.child))]

def back (byte : Bool) (l : Lift.Layer) (r : Result) (pc : Nat) :=
  Dispatch.Before (insert byte) pc 0 (saved l r)

def route (byte : Bool) (l : Lift.Layer) (r : Result) :=
  [Event.call (memory byte) [l.a.old] (.page l.a.page),
    .call (fixed byte) [] (width l.c.keyWidth),
    .call 26 [l.a.old, width l.c.keyWidth] l.a.rd,
    .call 139 [l.a.rd, .bytes l.key] (.fields [.word l.i, num l.child]),
    .call 29 [l.a.rd, .word l.i] (present (.word (l.a.sum l.i).toNat)),
    load l.c l.child l.data] ++
  (if l.right then [Event.call 28 [l.a.rd] (.word l.a.ps.length)] else []) ++
  [.call 183 (l.childSource.call l.rightmost) (success r.arg)] ++
  compare byte l r

-- Observe the next action after the recursive call and all its inputs.
-- Compare both the page number and the checksum for the skip case.
def BranchPath (byte : Bool) (l : Lift.Layer) (r : Result) :=
  ∃ pc, gate l r pc ∧
    back byte l r pc 0 (init (l.parent.call l.right)) (route byte l r)

open PageLog TreeFlow.Cascade

-- Strengthen Traversed at each level. The actual branch must pass the
-- selected child its own checksum, key, value and rightmost flag. The
-- recursive reply used at the gate is the reply used by the parent
-- write proof, including the separator and the optional sibling.
inductive Routed (b : Bool) (d : Directory) (s : Store) :
    Source → Bool → Result → List Request → List Page → Prop where
  | tip (t : Tip) {r rs} (base : t.Open d s)
      (path : Leaf b t.a t.x.i t.found t.right) (proved : t.Proved d s r rs) :
    Routed b d s t.a t.right r rs [t.a.p]
  | step (l : Lift.Layer) {r rs ids u ts db}
      (openPage : Parent l d s)
      (lower : Routed b d s l.childSource l.rightmost r rs ids)
      (path : BranchPath b l r)
      (same : Untouched rs l.p)
      (ran : PageLog.execute l.c s rs = some db)
      (upper : Rejoined l r (final d rs) db u ts) :
    Routed b d s l.parent l.right u (rs ++ ts) (l.p :: ids)

-- EntryMir checks the direct callees of insert_bytes and delete_key.
-- Check the additional recursive call sites here, including both
-- concrete lookups, leases, page-number equality and the repair.
def Named (p : Program) (i : Nat) (path : String) :=
  p.bodies[i]?.map (fun f => f.identity) =
    some (stringAppend "rust-path-v1::" path)

def Bound (byte : Bool) (p : Program) :=
  p.bodies[183]? = some (insert byte) ∧
  p.bodies[191]? = some (deletion byte) ∧
  p.bodies[190]? = some (eraseBranch byte) ∧
  p.bodies[181]? = some (eraseLeaf byte) ∧
  Named p (number byte)
    "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::get_page_number" ∧
  Named p (memory byte)
    "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::memory" ∧
  Named p (if byte then 12 else 7)
    "<tree_store::page_store::base::PageNumber as core::cmp::PartialEq>::eq" ∧
  Named p 26
    "tree_store::btree_base::BranchAccessor::<'_, tree_store::page_store::base::PageImpl>::new" ∧
  Named p 28
    "tree_store::btree_base::BranchAccessor::<'_, tree_store::page_store::base::PageImpl>::count_children" ∧
  Named p 29
    "tree_store::btree_base::BranchAccessor::<'_, tree_store::page_store::base::PageImpl>::child_checksum" ∧
  Named p 54 (if byte then
      "tree_store::btree_base::LeafAccessor::<'_>::position::<&[u8]>"
    else
      "tree_store::btree_base::LeafAccessor::<'_>::position::<u64>") ∧
  Named p 108 "tree_store::btree_base::is_single_large_value" ∧
  Named p 139 (if byte then
      "tree_store::btree_base::BranchAccessor::<'_, tree_store::page_store::base::PageImpl>::child_for_key::<&[u8]>"
    else
      "tree_store::btree_base::BranchAccessor::<'_, tree_store::page_store::base::PageImpl>::child_for_key::<u64>") ∧
  Named p 172 "tree_store::page_store::page_manager::PageAllocator::get_page_size" ∧
  let root := if byte then
      "tree_store::btree_mutator::MutateHelper::<'_, '_, &[u8], &[u8]>::"
    else "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u64>::"
  Named p 180 (stringAppend root "delete_leaf_at_position") ∧
  Named p 181 (stringAppend root "delete_leaf_helper") ∧
  Named p 189 (stringAppend root "apply_child_deletion_result") ∧
  Named p 190 (stringAppend root "delete_branch_helper")

end Direct.Path
