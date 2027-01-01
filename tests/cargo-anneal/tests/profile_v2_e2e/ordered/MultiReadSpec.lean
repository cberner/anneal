-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiEditSpec
import MultiGroupSpec

namespace Ordered.Multimap
open Spec TableProgress.Multi
open Dispatch (Data)

-- A pinned shared allocation contains the member's absolute span. The
-- grant is per slot, not per iterator request or direction. Read the
-- actual guard representation against any later version of the store.
def Shared (page : Bytes) (key : Data) (v : Bytes) :=
  ∃ lo hi, Fields.Slice page lo hi v ∧
    key = Update.oldGuard (.tagged 3 [.page page]) lo (hi - lo) Point.absent

def Held (g : Data) (v : Bytes) := ∀ s, Update.Guard.value s g = some v

-- Index the projected step by the observed item. Exhaustion and early
-- stop carry the actual high/low window and remaining length.
inductive Stream (l : Leaf) (key : Nat → Data) :
    Nat → Nat → List Scan.Side → List Scan.Reply → Prop where
  | stop {a b} (finish : Finished pool (inlineState (window l a b)) (b - a)) :
      Stream l key a b [] []
  | done {i ds rs} (d : Scan.Side) (call : AtEnd pool d (window l i i))
      (rest : Stream l key i i ds rs) : Stream l key i i (d :: ds) (.done :: rs)
  | front {a b ds rs e} (live : a < b)
      (call : AtIndex pool .front (window l a b) (window l (a+1) b) a (b-(a+1)) (key a))
      (read : Held (key a) e.1) (rest : Stream l key (a+1) b ds rs) :
      Stream l key a b (.front :: ds) (.item e :: rs)
  | back {a b ds rs e} (live : a < b)
      (call : AtIndex pool .back (window l a b) (window l a (b-1)) (b-1) (b-1-a) (key (b-1)))
      (read : Held (key (b-1)) e.1) (rest : Stream l key a (b-1) ds rs) :
      Stream l key a b (.back :: ds) (.item e :: rs)

variable {f : Bool}

def keyGuard (p : Pool) (e : Entry) (g : Scan.Guard) (bs : Bytes) :=
  if p.retired.isEmpty then (Point.guardAt ⟨g.page, bs⟩ g.keyLo g.keyHi).repr
  else copied e.1

-- In remove_all the iterator may free its pages on drop. The member
-- then comes from the copied key, not a pointer into a retired page.
def itemActions (i : Image f (some 0)) (p : Pool) : Actions :=
  { TableProgress.Multi.members p with
    item := fun n d e g bs =>
      subRow p n d e g bs ∧ (Scan.Backed i.world g e → i.store g.page = some bs →
        Held (keyGuard p e g bs) e.1) }

def contentsOf (i : Image f none) := i.rows .unbounded .unbounded

def Grants (bs : Bytes) (xs : Rows) : Group f → Prop
  | .leaf key n _ => n = xs.length ∧ ∀ i e, xs[i]? = some e → Shared bs (key i) e.1
  | .branch i _ _ _ _ => i.rows .unbounded .unbounded = xs

def ValuesAt (g : Scan.Guard) (bs : Bytes) (xs : Rows) (ds : List Scan.Side)
    (retire : Pool) : Group f → Prop
  | .leaf key n _ => Stream (embedded f g bs) key 0 n ds (Scan.normal xs ds)
  | .branch i _ _ _ _ => Walk i .unbounded .unbounded (itemActions i retire) ds ∧
      (Scan.Reliable i.world → ∃ v,
        Steps i.world (itemActions i retire) xs.length v (.live []) ds (Scan.normal xs ds))

-- A successful decode supplies the old collection's span and either
-- the indexed grants on that page or the matching member tree. This is
-- a service precondition, not an existence proof for the storage layer.
structure Opened (f : Bool) (raw : Bytes) (xs : Rows) where
  guard : Scan.Guard
  page : Bytes
  child : Group f
  span : Fields.Slice page guard.valueLo guard.valueHi raw
  grants : Grants page xs child

-- AllPageNumbersBtreeIter may choose its own order, but returns exactly
-- the pages of the old subtree. Drop receives the same vector in that
-- order. Even a singleton subtree switches to copies before release.
def Enumerates (t : View) (pages : List Page) :=
  pages.length = t.pages.length ∧ pages.Nodup ∧ ∀ p, p ∈ pages ↔ p ∈ t.pages

def Detached (g : Scan.Guard) (bs : Bytes) (xs : Rows) : Group f → Prop
  | .leaf key n fits => ∀ ds,
      ValuesAt g bs xs ds pool (.leaf (f := f) key n fits)
  | .branch i t sum root fits => ∀ pages, Enumerates t pages → ∀ handles : Pool,
      let owner := {handles with retired := pages.map TreeFlow.num}
      Finished owner subtree xs.length ∧
      (∀ e guard page, keyGuard owner e guard page = copied e.1) ∧
      ∀ ds, ValuesAt g bs xs ds owner (.branch i t sum root fits)

abbrev Decoder (f : Bool) := Point.Guard → Bytes → Group f
abbrev Plan := Nat → Entry → List Scan.Side

def visits (d : Decode) (decode : Decoder f) (plan : Plan) : Actions :=
  { groups decode plan with
    item := fun n dir e g bs =>
      let child := decode (collectionGuard g bs) e.2
      groupRow dir e g bs (plan n e) child ∧ Held (copied e.1) e.1 ∧
        (Grants bs (d e.2) child → ValuesAt g bs (d e.2) (plan n e) pool child) }

def Ranges (i : Image f none) (d : Decode) (a b : Endpoint Bytes) :=
  let xs := i.rows a b
  ordered i.cfg xs ∧
  (∀ k raw, (k, raw) ∈ xs ↔ lookup k (contentsOf i) = some raw ∧
    matchesLower i.cfg k a ∧ matchesUpper i.cfg k b) ∧
  ∀ (decode : Decoder f) plan ds, Walk i a b (visits d decode plan) ds

-- The outer search must terminate at the same collection supplied to
-- both borrowed and owned opens. A miss starts a real empty cursor.
def PointRead (i : Image f none) (d : Decode) (k : Bytes) :=
  let xs := contentsOf i
  readKey i.cfg i.store i.cmp (i.height+1) (i.source.map View.root) k = some (lookup k xs) ∧
  match lookup k xs with
  | none => ∀ (empty : Image f (some 0)), empty.source = none → ∀ ds,
      Walk empty .unbounded .unbounded (itemActions empty pool) ds
  | some raw => ∀ o : Opened f raw (d raw),
      Constructed o.guard o.page raw o.child ∧
      ∀ ds, ValuesAt o.guard o.page (d raw) ds pool o.child

def ascending (xs : Rows) := List.replicate xs.length Scan.Side.front

-- A detached subtree's pool comes from the page enumeration service.
-- Its iterator retains the original image, not the post-removal root.
def Removed (i : Image f none) (v : Config) (d after : Decode) (k : Bytes) :=
  let xs := contentsOf i
  let vs := group d xs k
  Take i.cfg v i.cmp d after xs k ∧ ordered v vs ∧
  Scan.normal vs (ascending vs) = vs.map Scan.Reply.item ∧
  match lookup k xs with
  | none => ∀ (empty : Image f (some 0)), empty.source = none → ∀ ds,
      Walk empty .unbounded .unbounded (itemActions empty pool) ds
  | some raw => ∀ o : Opened f raw vs, Detached o.guard o.page vs o.child

-- Promotion copies the entire encoded leaf, including any offset table.
-- Collapse cuts at total_length, not at the end of the allocation.
-- Re-read both copies without using the source's unused suffix.
def Conversion := ∀ c s p xs, Spec.leaf c s p xs →
  ∃ pad page, s p = some page ∧ page.take (leafSize c xs) = image c pad xs ∧
    readPage c s p = some (.leaf xs) ∧
    readPage c (fun _ => some (page.take (leafSize c xs))) p = some (.leaf xs) ∧
    ∀ tail, readPage c (fun _ => some (image c pad xs ++ tail)) p = some (.leaf xs)

structure Law : Prop where
  edits : Edits
  convert : Conversion
  counts : Code.Counts
  fetch : Code.Gets
  bounds : Code.Ranges
  point : ∀ f (i : Image f none) d k, PointRead i d k
  range : ∀ f (i : Image f none) d a b, Scan.Legal i.cfg a → Scan.Legal i.cfg b → Ranges i d a b
  removed : ∀ f (i : Image f none) v d after k, Valid i.cfg v d (contentsOf i) →
    Frame d after (contentsOf i) k → Removed i v d after k

end Ordered.Multimap
