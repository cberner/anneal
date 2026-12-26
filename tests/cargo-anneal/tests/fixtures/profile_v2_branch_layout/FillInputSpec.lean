-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FillMir
import RouteCodeSpec
import FlowVectorSpec
import RedirectSpec

namespace TreeFlow.Fill
open Spec Dispatch FillMir LeafErase PlanDelete

def Methods : Prop :=
  RouteCode.named program 0 body_0 false
    "tree_store::btree_mutator::fill::LeafBuilder::<'a, 'b>::new" ∧
  RouteCode.named program 1 body_1 false
    "tree_store::btree_mutator::fill::LeafBuilder::<'a, 'b>::push" ∧
  RouteCode.named program 2 body_2 false
    "tree_store::btree_mutator::fill::LeafBuilder::<'a, 'b>::push_all_except" ∧
  RouteCode.named program 3 body_3 false
    "tree_store::btree_mutator::fill::LeafBuilder::<'a, 'b>::push_all_except_indexes" ∧
  RouteCode.named program 4 body_4 false
    "tree_store::btree_mutator::fill::BranchBuilder::<'a, 'b>::new" ∧
  RouteCode.named program 5 body_5 false
    "tree_store::btree_mutator::fill::BranchBuilder::<'a, 'b>::replace_child" ∧
  RouteCode.named program 6 body_6 false
    "tree_store::btree_mutator::fill::BranchBuilder::<'a, 'b>::push_child" ∧
  RouteCode.named program 7 body_7 false
    "tree_store::btree_mutator::fill::BranchBuilder::<'a, 'b>::push_all"

def Accessors : Prop :=
  RouteCode.named program 8 body_8 false
    "tree_store::btree_mutator::fill::LeafBuilder::<'a, 'b>::push_all_except_indexes::{closure#0}" ∧
  RouteCode.named program 9 body_9 false
    "tree_store::btree_mutator::LeafAccessor::<'a>::num_pairs" ∧
  RouteCode.named program 10 body_10 true
    "tree_store::btree_mutator::LeafAccessor::<'a>::entry" ∧
  RouteCode.named program 11 body_11 false
    "tree_store::btree_mutator::Entry::<'a>::key" ∧
  RouteCode.named program 12 body_12 false
    "tree_store::btree_mutator::Entry::<'a>::value" ∧
  RouteCode.named program 13 body_13 true
    "tree_store::btree_mutator::BranchAccessor::<'a>::count_children" ∧
  RouteCode.named program 14 body_14 true
    "tree_store::btree_mutator::BranchAccessor::<'a>::child_page" ∧
  RouteCode.named program 15 body_15 true
    "tree_store::btree_mutator::BranchAccessor::<'a>::child_checksum" ∧
  RouteCode.named program 16 body_16 true
    "tree_store::btree_mutator::BranchAccessor::<'a>::key"

def Buffers : Prop :=
  RouteCode.named program 17 body_17 false
    "tree_store::btree_mutator::fill::Vec::<(&[u8], &[u8])>::with_capacity" ∧
  RouteCode.named program 18 body_18 false
    "tree_store::btree_mutator::fill::Vec::<(&[u8], &[u8])>::push" ∧
  RouteCode.named program 19 body_19 false
    "tree_store::btree_mutator::fill::Vec::<(tree_store::btree_mutator::PageNumber, u128)>::with_capacity" ∧
  RouteCode.named program 20 body_20 false
    "tree_store::btree_mutator::fill::Vec::<alloc::borrow::Cow<'_, [u8]>>::with_capacity" ∧
  RouteCode.named program 21 body_21 false
    "tree_store::btree_mutator::fill::Vec::<(tree_store::btree_mutator::PageNumber, u128)>::replace" ∧
  RouteCode.named program 22 body_22 false
    "tree_store::btree_mutator::fill::Vec::<(tree_store::btree_mutator::PageNumber, u128)>::push" ∧
  RouteCode.named program 23 body_23 false
    "tree_store::btree_mutator::fill::BranchBuilder::<'_, '_>::push_key::<&[u8]>" ∧
  RouteCode.named program 24 body_24 false
    "tree_store::btree_mutator::fill::Vec::<alloc::borrow::Cow<'_, [u8]>>::push"

def Code : Prop :=
  program.pointerWidthBits = 64 ∧ program.bodies.length = 25 ∧
    Methods ∧ Accessors ∧ Buffers

-- A vector handle records its length and initial reservation. The event
-- carries the entire item, including the deferred checksum or both
-- slices. The vector contract stores those items in call order.
def vec (n reserve : Nat) := Data.fields [.word n, .word reserve, unit]

def finished (b : Trusted.MirAst.Body) (value : Data) (pc : Nat) (s : Regs) :=
  ∃ t, step b pc s = some (t, .done unit) ∧ t 1 = some value

abbrev Update (b : Trusted.MirAst.Body) (args : List Data)
    (events : List Event) (value : Data) :=
  Path b (fun _ => False) (finished b value) 0 (init args) events

def Push (callee : Trusted.MirAst.Body) (n reserve : Nat) (x : Data) :=
  Update callee [vec n reserve, x] [] (vec (n + 1) reserve)

-- Bound an initial request for the largest element (a pair of slices).
-- This leaves allocation success and any later growth to the vector.
def Reserve (n : Nat) := 32 * n < 2^63

def leafData (c : Config) (r n k v : Nat) :=
  Data.fields [vec n r, width c.keyWidth, width c.valueWidth,
    .word k, .word v, allocator c, tracking]

def branchData (c : Config) (r n m k : Nat) :=
  Data.fields [vec n r, vec m (r - 1), .word k, width c.keyWidth,
    allocator c, tracking]

def LeafStart (c : Config) (r : Nat) :=
  Reserve r ∧ Trace body_17 [.word r] [] (vec 0 r) ∧
    Trace body_0 [allocator c, tracking, .word r, width c.keyWidth,
      width c.valueWidth] [.call 17 [.word r] (vec 0 r)] (leafData c r 0 0 0)

def BranchStart (c : Config) (r : Nat) :=
  Reserve r ∧ Reserve (r - 1) ∧ Trace body_19 [.word r] [] (vec 0 r) ∧
    Trace body_20 [.word (r - 1)] [] (vec 0 (r - 1)) ∧
    Trace body_4 [allocator c, tracking, .word r, width c.keyWidth]
      [.call 19 [.word r] (vec 0 r), .call 20 [.word (r - 1)] (vec 0 (r - 1))]
      (branchData c r 0 0 0)

def row (x : Entry) := Data.fields [.bytes x.1, .bytes x.2]

-- Check the updated scalar fields at return and the matching length
-- increment on the vector in the call. The caller projection records
-- the call but does not apply its effects to the enclosing receiver.
def AddRow (c : Config) (r n k v : Nat) (x : Entry) :=
  Push body_18 n r (row x) ∧
    Update body_1 [leafData c r n k v, .bytes x.1, .bytes x.2]
      [.call 18 [vec n r, row x] unit]
      (leafData c r n (k + x.1.length) (v + x.2.length))

def AddChild (c : Config) (r n m k : Nat) (x : Child) :=
  let b := branchData c r n m k
  Push body_22 n r (entryChild x) ∧
    Trace body_6 [b, num x.1, .word x.2.toNat]
      [.call 22 [vec n r, entryChild x] unit] unit

def AddKey (c : Config) (r n m k : Nat) (s : Bytes) :=
  let t := r - 1
  Push body_24 m t (.bytes s) ∧
    Update body_23 [branchData c r n m k, .bytes s]
      [.call 24 [vec m t, .bytes s] unit]
      (branchData c r n m (k + s.length))

def Replace (c : Config) (r n m k i : Nat) (x : Child) :=
  Trace body_21 [vec n r, .word i, entryChild x] [] unit ∧
    Trace body_5 [branchData c r n m k, .word i, num x.1, .word x.2.toNat]
      [.call 21 [vec n r, .word i, entryChild x] unit] unit

def nodes (a : Branch) : Nat → List Page → List Event
  | _, [] => []
  | i, p :: ps =>
    let vs := [a.rd, Data.word i]
    let sum := Data.word (a.sum i).toNat
    .call 14 vs (present (num p)) :: .call 15 vs (present sum) ::
      .call 6 [branchBuilder, num p, sum] unit :: nodes a (i + 1) ps

def keys (a : Branch) : Nat → List Bytes → List Event
  | _, [] => []
  | i, k :: ks =>
    .call 16 [a.rd, .word i] (present (.bytes k)) ::
      .call 23 [branchBuilder, .bytes k] unit :: keys a (i + 1) ks

def count (a : Branch) := Event.call 13 [a.rd] (.word a.ps.length)

def PushAll (a : Branch) :=
  Trace body_7 [branchBuilder, a.rd]
    (count a :: (nodes a 0 a.ps ++ count a :: keys a 0 a.ks)) unit

-- Apply the one indexed assignment to the list of pairs. The page
-- vector and the checksum function used by Redirect must name the
-- resulting entries, including when replacing the last slot.
def zipped (sums : BranchBuild.Checksums) : Nat → List Page → List Child
  | _, [] => []
  | i, p :: ps => (p, sums i) :: zipped sums (i + 1) ps

def Redirected (r : Redirect) :=
  PushAll r.a ∧
    Replace r.a.c r.a.ps.length r.a.ps.length r.a.ks.length
      r.a.ks.flatten.length r.i (r.child, stale) ∧
    (zipped r.a.sum 0 r.a.ps).set r.i (r.child, stale) =
      zipped r.sums 0 (r.a.ps.set r.i r.child)

-- Preserve the original source position of every read. The skip
-- constructor consumes the leading deletion, including in consecutive
-- runs. No call reads an entry at a deleted position.
def send (rd : Data) (i : Nat) (x : Entry) : List Event :=
  [.call 10 [rd, .word i] (present (row x)),
   .call 11 [row x] (.bytes x.1), .call 12 [row x] (.bytes x.2),
   .call 1 [leafBuilder, .bytes x.1, .bytes x.2] unit]

inductive Stream (rd : Data) :
    Nat → List Nat → List Entry → List Entry → List Event → Prop where
  | done (i) : Stream rd i [] [] [] []
  | keep {i ids xs ys es} (x : Entry) (live : ids.head? ≠ some i)
      (next : Stream rd (i + 1) ids xs ys es) :
      Stream rd i ids (x :: xs) (x :: ys) (send rd i x ++ es)
  | skip {i ids xs ys es} (x : Entry)
      (next : Stream rd (i + 1) ids xs ys es) :
      Stream rd i (i :: ids) (x :: xs) ys es

def SendAll (rd : Data) (xs : List Entry) (ids : List Nat) :=
  ∃ es, Stream rd 0 ids xs (survivors ids 0 xs) es ∧
    Trace body_3 [leafBuilder, rd, indices ids]
      (.call 9 [rd] (.word xs.length) :: es) unit

def Select (rd : Data) (id : Option Nat) :=
  let indexes := id.toList
  let v := match id with
    | some i => present (.word i)
    | none => absent
  Trace body_2 [leafBuilder, rd, v]
    [.call 3 [leafBuilder, rd, indices indexes] unit] unit

def Fields (x : Entry) :=
  Trace body_11 [row x] [] (.bytes x.1) ∧
  Trace body_12 [row x] [] (.bytes x.2)

-- Constructors reserve space before knowing the final number of
-- entries. Check every push at its own prefix, including interleaved
-- key and child pushes. The reserve can differ from the final length.
def RowsIn (c : Config) (xs : List Entry) :=
  ∀ r, r < 2^58 → LeafStart c r ∧
    ∀ pre x post, xs = pre ++ x :: post →
      AddRow c r pre.length (pre.map Prod.fst).flatten.length
        (pre.map Prod.snd).flatten.length x

def PartsIn (c : Config) (n : Nat) (ks : List Bytes) :=
  ∀ r, 1 ≤ r → r < 2^58 → BranchStart c r ∧
    (∀ i pre post x, i < n → ks = pre ++ post →
      AddChild c r i pre.length pre.flatten.length x) ∧
    ∀ i pre x post, i ≤ n → ks = pre ++ x :: post →
      AddKey c r i pre.length pre.flatten.length x

def Law : Prop :=
  Code ∧
    (∀ c xs, xs.length < 2^64 → payload xs < 2^64 → RowsIn c xs) ∧
    (∀ c n ks, n < 2^64 → ks.length < 2^64 → ks.flatten.length < 2^64 →
      PartsIn c n ks) ∧
    (∀ c page id, Select (view c page) id) ∧
    (∀ x, Fields x) ∧
    (∀ c s p xs page ids, leaf c s p xs → s p = some page → Legal xs.length ids →
      Trace body_9 [view c page] [] (.word xs.length) ∧ SendAll (view c page) xs ids) ∧
    (∀ a : Branch, a.ps.length = a.ks.length + 1 → PushAll a) ∧
    ∀ r : Redirect, r.a.ps.length = r.a.ks.length + 1 →
      r.a.ps[r.i]? = some r.before → Redirected r

end TreeFlow.Fill
