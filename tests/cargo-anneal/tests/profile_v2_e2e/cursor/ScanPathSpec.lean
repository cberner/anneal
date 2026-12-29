-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanWindowSpec
import FieldsSpec

namespace Scan
open Spec

-- Predicates on the arguments and results of the two search methods.
-- Each production search must supply Point.Leaf or Point.Branch.
structure Queries where
  leaf : Bytes → List Entry → Bytes → Nat → Bool → Prop
  branch : Page → Bytes → List Bytes → Bytes → Nat → Bool → Page → Prop

def Routing (c : Config) (cmp : Compare) (q : Queries) : Prop :=
  (∀ page xs, Fields.LeafFields c page xs → ordered c xs → ∀ k,
    ∃ i hit, Located c (xs.map Prod.fst) k i hit ∧
      position cmp k (xs.map Prod.fst) = some (i, hit) ∧
      q.leaf page xs k i hit) ∧
  (∀ p page vs ks used,
    Fields.BranchFields c page used (vs.map View.root) ks →
    Partition c vs ks → live vs → ∀ k,
    ∃ i hit v, vs[i]? = some v ∧ Located c ks k i hit ∧
      position cmp k ks = some (i, hit) ∧ q.branch p page ks k i hit v.root)

def model (cmp : Compare) : Queries where
  leaf := fun _ xs k i hit => position cmp k (xs.map Prod.fst) = some (i, hit)
  branch := fun _ page ks k i hit next =>
    position cmp k ks = some (i, hit) ∧ Fields.ChildAt page ks.length i next

-- Inputs fixed throughout a read-only scan. The resolver can fail on any
-- request, including a repeat. The history lists successes, newest first.
structure World where
  cfg : Config
  store : Store
  cmp : Compare
  search : Queries
  allow : List Page → Page → Bool

def edge : Side → Gap Bytes
  | .front => .start
  | .back => .past

def offset (i : Nat) (hit : Bool) : Nat := if hit then i + 1 else i

inductive LeafSlot (w : World) (page : Bytes) (xs : List Entry) :
    Gap Bytes → Nat → Prop where
  | first : LeafSlot w page xs .start 0
  | last : LeafSlot w page xs .past xs.length
  | before {k i hit} (probe : w.search.leaf page xs k i hit)
      (result : position w.cmp k (xs.map Prod.fst) = some (i, hit)) :
      LeafSlot w page xs (.before k) i
  | after {k i hit} (probe : w.search.leaf page xs k i hit)
      (result : position w.cmp k (xs.map Prod.fst) = some (i, hit))
      (bound : offset i hit ≤ xs.length) :
      LeafSlot w page xs (.afterKey k) (offset i hit)

inductive ChildSlot (w : World) (p : Page) (page : Bytes) (ks : List Bytes)
    (next : Page) : Gap Bytes → Nat → Prop where
  | first : ChildSlot w p page ks next .start 0
  | last : ChildSlot w p page ks next .past ks.length
  | before {k i hit} (probe : w.search.branch p page ks k i hit next)
      (result : position w.cmp k ks = some (i, hit)) :
      ChildSlot w p page ks next (.before k) i
  | after {k i hit} (probe : w.search.branch p page ks k i hit next)
      (result : position w.cmp k ks = some (i, hit)) :
      ChildSlot w p page ks next (.afterKey k) i

-- A root-to-leaf sequence of accessor calls, with the actual page images.
-- Used both by seek and after crossing into an adjacent subtree.
inductive Down (w : World) (g : Gap Bytes) : Page → Focus → Prop where
  | tip {p page xs i}
      (load : w.store p = some page) (fields : Fields.LeafFields w.cfg page xs)
      (slot : LeafSlot w page xs g i) :
      Down w g p ⟨[], ⟨p, i, xs.length⟩⟩
  | step {p page used ps ks i next x}
      (load : w.store p = some page)
      (fields : Fields.BranchFields w.cfg page used ps ks)
      (slot : ChildSlot w p page ks next g i)
      (child : ps[i]? = some next) (bytes : Fields.ChildAt page ks.length i next)
      (rest : Down w g next x) :
      Down w g p ⟨⟨p, i⟩ :: x.path, x.tip⟩

inductive Adjacent (count i : Nat) : Side → Option Nat → Prop where
  | next (h : i + 1 < count) : Adjacent count i .front (some (i + 1))
  | last (h : i + 1 = count) : Adjacent count i .front none
  | prev {j} (h : i = j + 1) : Adjacent count i .back (some j)
  | first (h : i = 0) : Adjacent count i .back none

-- The reverse walk through the saved path skips saturated ancestors. At
-- the first usable sibling it changes one index and truncates the vector.
inductive Swing (w : World) (d : Side) :
    List Frame → Option (List Frame × Page) → Prop where
  | root : Swing w d [] none
  | skip {a p i page used ps ks result}
      (load : w.store p = some page)
      (fields : Fields.BranchFields w.cfg page used ps ks)
      (index : i < ps.length) (stop : Adjacent ps.length i d none)
      (up : Swing w d a result) :
      Swing w d (a ++ [⟨p, i⟩]) result
  | found {a p i page used ps ks j next}
      (load : w.store p = some page)
      (fields : Fields.BranchFields w.cfg page used ps ks)
      (index : i < ps.length) (go : Adjacent ps.length i d (some j))
      (child : ps[j]? = some next) (bytes : Fields.ChildAt page ks.length j next) :
      Swing w d (a ++ [⟨p, i⟩]) (some (a ++ [⟨p, j⟩], next))

def prepend (a : List Frame) (x : Focus) : Focus := ⟨a ++ x.path, x.tip⟩

inductive Move (w : World) (d : Side) (x : Focus) : Option Focus → Prop where
  | stop (up : Swing w d x.path none) : Move w d x none
  | go {a p y} (up : Swing w d x.path (some (a, p)))
      (down : Down w (edge d) p y) :
      Move w d x (some (prepend a y))

end Scan
