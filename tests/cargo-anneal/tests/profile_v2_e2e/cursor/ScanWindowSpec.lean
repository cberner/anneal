-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec

namespace Scan
open Spec

-- Read-only range iteration at redb c64caaa41b960e0daa5bb3e06e91f88387c39dda.
-- A row is the key and value bytes of an EntryGuard. Its page and both byte
-- ranges must keep denoting that row for the lifetime of this snapshot.
inductive Side where
  | front
  | back

inductive Reply where
  | item (row : Entry)
  | done
  | error (page : Page)
  | previousIo

-- The client's observation after any finite sequence of calls. The
-- first error identifies a failing page read in Executes. Later requests
-- return PreviousIo regardless of the side that requested the read.
inductive Answers : List Entry → List Side → List Reply → Prop where
  | stop {xs} : Answers xs [] []
  | empty {ds rs} (side) : Answers [] ds rs →
      Answers [] (side :: ds) (.done :: rs)
  | front {xs ds rs} (row) : Answers xs ds rs →
      Answers (row :: xs) (.front :: ds) (.item row :: rs)
  | back {xs ds rs} (row) : Answers xs ds rs →
      Answers (xs ++ [row]) (.back :: ds) (.item row :: rs)
  | error {xs ds} (side) (p : Page) :
      Answers xs (side :: ds) (.error p :: List.replicate ds.length .previousIo)

-- Redb accepts every combination of encoded bounds. Reversed ranges and
-- equal bounds with either end excluded are empty. In particular no caller
-- has to show that either endpoint occurs in the tree. Bound vectors fit
-- isize on the pinned target. For u64 keys they contain exactly eight
-- little-endian bytes. A byte string can have any length, including zero,
-- subject to the same vector size limit.
def Legal (c : Config) : Endpoint Bytes → Prop
  | .unbounded => True
  | .included q | .excluded q =>
    q.length < 2 ^ 63 ∧ ∀ w, c.keyWidth = some w → q.length = w

-- The left list is exactly the initial segment strictly before this gap.
def Cut (cmp : Compare) (gap : Gap Bytes) (l r : List Entry) : Prop :=
  (∀ e, e ∈ l → earlier cmp e gap = true) ∧
  (∀ e, e ∈ r → earlier cmp e gap = false)

structure Frame where
  page : Page
  child : Nat

structure Tip where
  page : Page
  pos : Nat
  len : Nat

structure Focus where
  path : List Frame
  tip : Tip

-- Each saved index selects the same subtree whose pages and rows appear in
-- the parent. The lists outside it also fix the rank of the gap at the root.
-- Different paths can represent the same gap between neighboring leaves.
structure Level (c : Config) (s : Store) (h : Nat) (t : View)
    (vs : List View) (ks : List Bytes) : Prop where
  data : ∃ raw, branch c s t.root (vs.map View.root) ks raw
  split : Partition c vs ks
  rows : t.rows = contents vs
  below : t.below = vs.flatMap View.pages
  disjoint : t.pages.Pairwise separate
  children : subtrees c s h vs

inductive AtGap (c : Config) (s : Store) :
    Nat → View → Focus → List Entry → List Entry → Prop where
  | here {t : View} {l r} (data : leaf c s t.root t.rows)
      (rows : t.rows = l ++ r) :
      AtGap c s 0 t ⟨[], ⟨t.root, l.length, t.rows.length⟩⟩ l r
  | via {h t a u b ks x l r}
      (level : Level c s h t (a ++ u :: b) ks)
      (child : AtGap c s h u x l r) :
      AtGap c s (h + 1) t ⟨⟨t.root, a.length⟩ :: x.path, x.tip⟩
        (contents a ++ l) (r ++ contents b)

-- A side stays lazy until the caller first requests it. An initialized
-- side retains a concrete path, including when there are no rows left.
inductive End where
  | pending
  | active (focus : Focus)

def Holds (c : Config) (s : Store) (cmp : Compare) (h : Nat) (t : View)
    (gap : Gap Bytes) (l r : List Entry) : End → Prop
  | .pending => Cut cmp gap l r
  | .active x => AtGap c s h t x l r

-- The unread interval is always stored in key order. Iteration may change
-- direction at every call. The front consumes the first element of xs and
-- the back consumes its last. When xs is empty, both sides denote one gap.
def Window (c : Config) (s : Store) (cmp : Compare) (h : Nat) (t : View)
    (a b : Endpoint Bytes) (front back : End) (xs : List Entry) : Prop :=
  ∃ l r, t.rows = l ++ xs ++ r ∧
    Holds c s cmp h t (lower a) l (xs ++ r) front ∧
    Holds c s cmp h t (upper b) (l ++ xs) r back

open Trusted.MirSemantics

def isLt : OrderingVal → Bool
  | .less => true
  | _ => false

def isGt : OrderingVal → Bool
  | .greater => true
  | _ => false

def isLe (x : OrderingVal) := !isGt x
def isGe (x : OrderingVal) := !isLt x

def inverted (cmp : Compare) : Endpoint Bytes → Endpoint Bytes → Bool
  | .unbounded, _ | _, .unbounded => false
  | .included a, .included b => isGt (cmp a b)
  | .included a, .excluded b
  | .excluded a, .included b
  | .excluded a, .excluded b => isGe (cmp a b)

end Scan
