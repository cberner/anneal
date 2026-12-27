-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryResumeSpec

namespace Direct.Publish
open Spec Dispatch TreeFlow PlanDelete TreeFlow.RemovePath
open Trusted.MirAst

def finish (byte : Bool) :=
  if byte then ByteProgram.body_165 else WordProgram.body_165

def Linked (byte : Bool) (p : Program) :=
  p.bodies[165]? = some (finish byte) ∧ (finish byte).locals.length < 1000 ∧
  Path.Named p 18 "snapshot::<alloc::sync::Arc<[u8]>>::bytes" ∧
  Path.Named p 20 "snapshot::<alloc::sync::Arc<[u8]>>::drop" ∧
  Path.Named p 50 "tree_store::btree_base::LeafAccessor::<'a>::num_pairs" ∧
  Path.Named p 115 "tree_store::btree_mutator::DeletedPairs::len" ∧
  Path.Named p 124 (if byte then
    "tree_store::btree_mutator::MutateHelper::<'_, '_, &[u8], &[u8]>::push_all_except_deleted"
    else "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u64>::push_all_except_deleted")

-- Block 62 writes through self.root, then jumps to the return block.
-- Check the cell after both steps, for every previous header.
def Tail (byte : Bool) (root : Data) :=
  Dispatch.Path (finish byte) (fun _ => False)
    (stores (finish byte) 62 67 (success unit) root)

-- Arc::deref lends the same tracker to the new builder. Account for
-- this operation at the transition between the two paths. Check the
-- actual operand and the statements leading to it in the captured MIR.
def lend (byte : Bool) (root : Data) (es : List Event) (pc : Nat) (s : Regs) :=
  Resume.borrow (finish byte) (fun k t => Tail byte root k t es) pc s

def Rebuild (byte : Bool) (root : Data) (es : List Event) :=
  Dispatch.Path (finish byte) (fun _ => False) (lend byte root es)

def set (q : Page) (sum n : Nat) :=
  Event.call 44 [num q, .word sum, .word n] (header q sum n)

def complete (byte : Bool) (p : Page) (n : Nat) :=
  [Event.call (if byte then 10 else 5) [writable p] (num p),
    set p 999 n, .call 15 [writable p] unit]

def push (x : Child) :=
  Event.call 39 [branchBuilder, num x.1, .word x.2.toNat] unit

def build (byte : Bool) (p : Page) (n : Nat) :=
  Event.call 159 [branchBuilder] (success (writable p)) :: complete byte p n

def branch (byte : Bool) (c : Config) (b : Parts) (p : Page) (n : Nat) :=
  [Event.call (Path.fixed byte) [] (width c.keyWidth),
    .call 38 [allocator c, tracking, .word b.nodes.length, width c.keyWidth]
      branchBuilder] ++
  b.nodes.map push ++ b.keys.map (pushKey 34) ++ build byte p n

def read (byte : Bool) (a : Cut) :=
  [Event.call 18 [.bytes a.page] (.bytes a.page),
    .call (Path.fixed byte) [] (width a.c.keyWidth),
    .call (Path.fixed byte) [] (width a.c.valueWidth),
    .call 49 [.bytes a.page, width a.c.keyWidth, width a.c.valueWidth] a.rd]

def leaf (byte : Bool) (a : Cut) (sel : Data) :=
  let size := Event.call 50 [a.rd] (.word a.n)
  let count := Event.call 115 [sel] (.word a.ids.length)
  [size, count,
    .call (Path.fixed byte) [] (width a.c.keyWidth),
    .call (Path.fixed byte) [] (width a.c.valueWidth),
    .call 69 [allocator a.c, tracking, .word a.kept,
      width a.c.keyWidth, width a.c.valueWidth] leafBuilder,
    .call 124 [leafBuilder, a.rd, sel] unit,
    .call 162 [leafBuilder] (success (writable a.q)), size, count] ++
    complete byte a.q a.kept ++ [.call 20 [.bytes a.page] unit]

-- The five result variants determine both the call trace and the
-- page, checksum and length finally installed. A collapsed root
-- preserves its child's checksum. A rebuilt root uses DEFERRED.
def Writes (byte : Bool) (c : Config) (n : Nat) (r : Reply)
    (root : Option Child) :=
  let cell := endRoot n root
  match r, root with
    | .empty, none =>
      ∀ old, Tail byte cell 0 (Finish.initial c old gone n) []
    | .tree q, some _ =>
      ∀ old, Tail byte cell 0 (Finish.initial c old (subtree q) n) [set q 999 n]
    | .child x, some _ =>
      ∀ old, Tail byte cell 0 (Finish.initial c old (collapse x.1 x.2.toNat) n)
        [set x.1 x.2.toNat n]
    | .leaf j, some _ =>
      ∀ old, Rebuild byte cell (leaf byte j.a j.sel) 0
        (Finish.initial c old (pendingLeaf j.a.page j.sel) n) (read byte j.a)
    | .branch b, some x =>
      ∀ old, Rebuild byte cell (branch byte c b x.1 n) 0
        (Finish.initial c old b.result n) []
    | _, _ => False

end Direct.Publish
