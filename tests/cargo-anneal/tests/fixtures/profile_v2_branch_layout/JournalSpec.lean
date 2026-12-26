-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BuilderBudgetSpec
import EditTraceSpec
import EraseTraceSpec
import LeafExecSpec
import RawExecSpec
import BranchReaderSpec

namespace PageLog
open Spec BuilderBudget LeafErase
open BranchBuild (Checksums)
open LeafEdit (accepts)

-- A separate directory describes expected pages. It has no offset
-- tables, checksums, padding or unused bytes. The input conditions for
-- later operations consult this directory and never consult the result
-- of a previous byte write.
abbrev Directory := Page → Option Node

def put {α : Type} (s : Page → Option α) (p : Page) (out : Option α) :
    Page → Option α :=
  fun q => if q.region = p.region ∧ q.index = p.index ∧ q.order = p.order
    then out else s q

def childrenValid (ps : List Page) := ∀ q, q ∈ ps → q.valid

def Valid (c : Config) (s : Store) (p : Page) : Node → Prop
  | .leaf xs => leaf c s p xs
  | .branch ps ks =>
    childrenValid ps ∧ ∃ used, branch c s p ps ks used

def Present (c : Config) (s : Store) (d : Directory) :=
  ∀ p node, d p = some node → Valid c s p node

-- The structural count is the number of rows on this tree's live
-- leaves. Enumerate them by physical start to witness distinctness,
-- independently of key order. A directory can cover other trees too.
def slot (p : Page) := 1048576 * p.region + p.start

def CountedFrom (d : Directory) : Nat → List (Page × List Entry) → Prop
  | _, [] => True
  | lo, (p, xs) :: rest =>
    lo ≤ slot p ∧ d p = some (.leaf xs) ∧ CountedFrom d (slot p + 1) rest

def Counted (d : Directory) (n : Nat) :=
  ∃ leaves, CountedFrom d 0 leaves ∧ n = (leaves.map Prod.snd).flatten.length

def Reads (c : Config) (s : Store) (p : Page) (node : Node) :=
  readPage c s p = some node ∧
    ∃ page, s p = some page ∧
      match node with
      | .leaf xs => ∃ bs, Reader.Leaf c page xs bs
      | .branch ps ks =>
        ∃ used ws bs, branch c s p ps ks used ∧
          BranchReader.Reads c page used ps ks ws bs

def Disjoint (d : Directory) :=
  ∀ p q a b, d p = some a → d q = some b → p ≠ q → separate p q

-- The allocator grants an exclusive region. A retired page can be reused
-- when no surviving directory entry intersects it.
def Fresh (d : Directory) (p : Page) :=
  ∀ q a, d q = some a → separate p q

def extent (c : Config) (p : Page) := c.pageSize * 2 ^ p.order

-- Page operations after search and disposition decisions. An in-place
-- single removal enters this sequence only when the value guard drops.
-- A same-size patch writes either the exclusive source itself or
-- a fresh copy, leaving any committed source available to a guard.
inductive Op where
  | buildLeaf (buffer : Bytes) (xs : List Entry)
  | buildBranch (buffer : Bytes) (ps : List Page) (ks : List Bytes)
      (sums : Checksums)
  | insert (l r : List Entry) (k v : Bytes)
  | replace (l r : List Entry) (k old v : Bytes)
  | patch (src : Page) (l r : List Entry) (k old v : Bytes)
  | erase (xs : List Entry) (ids : List Nat) (one : Bool)
  | copyBranch (src : Page) (ps : List Page) (ks : List Bytes)
  | redirect (ps : List Page) (ks : List Bytes) (i : Nat)
      (child : Page) (sum : BitVec 128)
  | retire

structure Request where
  target : Page
  op : Op

def expected : Op → Option Node
  | .buildLeaf _ xs => some (.leaf xs)
  | .buildBranch _ ps ks _ => some (.branch ps ks)
  | .insert l r k v | .replace l r k _ v | .patch _ l r k _ v =>
    some (.leaf (l ++ (k, v) :: r))
  | .erase xs ids _ => some (.leaf (survivors ids 0 xs))
  | .copyBranch _ ps ks => some (.branch ps ks)
  | .redirect ps ks i child _ => some (.branch (ps.set i child) ks)
  | .retire => none

def advance (d : Directory) (r : Request) :=
  put d r.target (expected r.op)

def Ready (c : Config) (d : Directory) (p : Page) : Op → Prop
  | .buildLeaf old xs =>
    Fresh d p ∧ Buffer c p old (leafSize c xs) ∧
      xs ≠ [] ∧ xs.length ≤ 65535 ∧ ordered c xs ∧
      Width c.keyWidth (xs.map Prod.fst) ∧
      Width c.valueWidth (xs.map Prod.snd) ∧ LeafEnds c xs
  | .buildBranch old ps ks _ =>
    Fresh d p ∧ Buffer c p old (BranchBuild.size c.keyWidth ks) ∧
      ks ≠ [] ∧ ks.length ≤ 65535 ∧ ps.length = ks.length + 1 ∧
      childrenValid ps ∧ Width c.keyWidth ks ∧ BranchEnds c ks
  | .insert l r k v =>
    d p = some (.leaf (l ++ r)) ∧ LeafEdit.gap c l r k ∧
      accepts c.keyWidth k ∧ accepts c.valueWidth v ∧
      LeafEdit.insertSpace c (extent c p) (leafSize c (l ++ r))
        (l ++ r).length k v ∧ (0 < p.order → r = [])
  | .replace l r k old v =>
    let xs := l ++ (k, old) :: r
    d p = some (.leaf xs) ∧ accepts c.valueWidth v ∧
      LeafEdit.replaceSpace (extent c p) (leafSize c xs) old v
  | .patch src l r k old v =>
    (Fresh d p ∨ p = src) ∧ p.valid ∧ extent c p = extent c src ∧
      d src = some (.leaf (l ++ (k, old) :: r)) ∧ v.length = old.length
  | .erase xs ids one =>
    d p = some (.leaf xs) ∧ ids ≠ [] ∧ Legal xs.length ids ∧
      ids.length < xs.length ∧ (one = true → ∃ i, ids = [i])
  | .copyBranch src ps ks =>
    Fresh d p ∧ p.valid ∧ extent c p = extent c src ∧
      d src = some (.branch ps ks)
  | .redirect ps ks i child _ =>
    d p = some (.branch ps ks) ∧ i < ps.length ∧ child.valid
  | .retire => ∃ node, d p = some node

-- Collect both ranges before touching any slot. In particular, the
-- value table starts after the old number of key pointers.
def collect (c : Config) (page : Bytes) (ids : List Nat) :=
  ids.map fun i => Removal.mk i
    ⟨LeafEdit.keyAt c page i, LeafEdit.keyAt c page (i + 1)⟩
    ⟨LeafEdit.valueAt c page i, LeafEdit.valueAt c page (i + 1)⟩

-- Outer none records a failed request. Inner none releases a page.
-- The directory is never an input to the byte calculation.
noncomputable def effect (c : Config) (s : Store) (p : Page) :
    Op → Option (Option Bytes)
  | .buildLeaf old xs => some (some ((layout c xs).build old xs).page)
  | .buildBranch old ps ks sums =>
    (BranchBuild.build false c.keyWidth ps ks sums old).map some
  | .insert l _ k v =>
    ((s p).bind (LeafEdit.insert c l.length k v)).map some
  | .replace l _ _ _ v =>
    ((s p).bind (LeafEdit.replace c l.length v)).map some
  | .patch src l _ _ _ v =>
    (s src).map fun page =>
      some (LeafEdit.write page (LeafEdit.valueAt c page l.length) v)
  | .erase _ ids one =>
    (s p).map fun page => some (removeRanges one c (LeafEdit.count page)
      (LeafEdit.total c page) (collect c page ids) page)
  | .copyBranch src _ _ => (s src).map some
  | .redirect _ _ i child sum =>
    (s p).map fun page => some (BranchBuild.writeChildPage page i child sum)
  | .retire => some none

def Prepared (c : Config) (d : Directory) : List Request → Prop
  | [] => True
  | r :: rest => Ready c d r.target r.op ∧ Prepared c (advance d r) rest

noncomputable def execute (c : Config) (s : Store) :
    List Request → Option Store
  | [] => some s
  | r :: rest => (effect c s r.target r.op).bind fun out =>
    execute c (put s r.target out) rest

def final (d : Directory) : List Request → Directory
  | [] => d
  | r :: rest => final (advance d r) rest

end PageLog
