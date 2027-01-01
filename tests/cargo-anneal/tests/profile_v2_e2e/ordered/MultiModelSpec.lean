-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiBuildSpec
import MultiRetireSpec

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi

-- A successful tree search splits the outer sequence at k. For a
-- missing key the same split identifies the insertion point. An
-- accessor position or a member-tree search supplies the inner split.
def clean (d : Config) (k : Bytes) (xs : Rows) :=
  ∀ e, e ∈ xs → k ≠ e.1 ∧ e.2 ≠ [] ∧ e.2.Pairwise d.lt

structure Place (c d : Config) (k : Bytes) where
  l : Rows
  r : Rows
  left : clean d k l
  right : clean d k r
  order : (l.map Prod.fst ++ k :: r.map Prod.fst).Pairwise c.lt

variable {c d : Config} {k : Bytes}

def Place.rows (p : Place c d k) (xs : List Bytes) := p.l ++ slot k xs p.r

def Ordered (c d : Config) (rows : Rows) :=
  (rows.map Prod.fst).Pairwise c.lt ∧
  ∀ e, e ∈ rows → e.2 ≠ [] ∧ e.2.Pairwise d.lt

def Exact (p : Place c d k) (xs : List Bytes) :=
  Ordered c d (p.rows xs) ∧ atKey k (p.rows xs) = xs ∧
  pairs (p.rows xs) = pairs p.l + xs.length + pairs p.r ∧
  ∀ q, q ≠ k → atKey q (p.rows xs) = atKey q (p.rows [])

def Frames := ∀ c d k (p : Place c d k) xs, xs.Pairwise d.lt → Exact p xs

def Split (d : Config) (l r : List Bytes) (v : Bytes) :=
  (l ++ r).Pairwise d.lt ∧ (∀ x, x ∈ l → d.lt x v) ∧
  (∀ x, x ∈ r → d.lt v x) ∧ v ∉ l ++ r

-- An absent pair and the corresponding present pair are related in
-- both directions. All four return flags use the same two states.
-- Include the exact append stream on an inline rebuild. A promotion
-- copies the old leaf into the tree before inserting, and a collapse
-- copies the used prefix of the post-deletion leaf.
def PairChange (f : Bool) (a b : Key f) (p : Place c d (bytes f a))
    (l r : List Bytes) :=
  let v := bytes f b
  let xs := l ++ r
  let ys := l ++ v :: r
  let n := pairs (p.rows xs)
  Exact p xs ∧ Exact p ys ∧ v ∉ xs ∧ v ∈ ys ∧
  (∀ x, x ∈ ys ↔ x = v ∨ x ∈ xs) ∧
  pairs (p.rows ys) = n + 1 ∧
  appended (rebuild true xs.length l.length v 0 xs) = ys ∧
  appended (rebuild false ys.length l.length v 0 ys) = xs ∧
  ∀ raw, miss n a b raw ∧ duplicate (n+1) a b raw l.length ∧
    treeInsert (n+1) (n+1) 1 a b raw (present unit) ∧
    (n + 1 < 2 ^ 64 →
      treeInsert n (n+1) 0 a b raw absent ∧
      ∀ len req cap,
        (xs = [] → singleton n a b req cap ∧ last n a b raw) ∧
        (xs ≠ [] →
          (∀ tail sum, reduction n a b raw tail sum xs.length len cap) ∧
          (v.length ≤ len → Shrink n a b raw l.length len req ys) ∧
          (len + v.length < 2 ^ 64 →
            promotion n a b raw l.length xs.length len req cap ∧
            (req < cap / 2 → xs.length + 1 < 65536 →
              Grow n a b raw l.length len req cap xs))))

def Changes := ∀ c d f (a b : Key f) (p : Place c d (bytes f a)) l r,
  Split d l r (bytes f b) → PairChange f a b p l r

-- Removing the group returns the original ordered members and leaves
-- exactly the two outer fragments. The iterator owns its old pages even
-- when the client stops before the first advance.
def Clear := ∀ c d f (a : Key f) (p : Place c d (bytes f a)) xs,
  xs.Pairwise d.lt →
  let n := pairs (p.rows xs)
  Exact p xs ∧ Exact p [] ∧ n - xs.length = pairs (p.rows []) ∧
  (xs = [] → unloaded n (value f a)) ∧
  (xs ≠ [] → ∀ g bs raw (group : Group f), Represents g bs xs group →
    Constructed g bs raw group ∧ Removed n (value f a) g bs raw group)

end TableProgress.Multi.Map
