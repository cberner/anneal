-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiOpenSpec

namespace TableProgress.Multi
open Spec Dispatch Point TableApi

-- Check the resolved target of the call at either end. Box forwards to
-- the same iterator, changing only the receiver. These four additional
-- layouts use the same projected bodies as the two ordinary layouts.
def Link (groups items : List Scan.Instance) (front back next prev : Instance)
    (boxedNext boxedBack memberNext memberBack : String) :=
  Scan.Shared groups ∧ Scan.Shared items ∧
  groups.map Scan.Instance.method = Scan.Mir.words.map Scan.Instance.method ∧
  items.map Scan.Instance.method = Scan.Mir.words.map Scan.Instance.method ∧
  front.method = .outerNext ∧ back.method = .outerBack ∧
  next.method = .multiNext ∧ prev.method = .multiBack ∧
  (∃ name, front.targets[0]? = some (0, name) ∧ Scan.Named groups 49 .next name) ∧
  (∃ name, back.targets[0]? = some (0, name) ∧ Scan.Named groups 0 .nextBack name) ∧
  next.targets[4]? = some (6, boxedNext) ∧ prev.targets[4]? = some (6, boxedBack) ∧
  Scan.Named items 49 .next memberNext ∧ Scan.Named items 0 .nextBack memberBack

def Linked :=
  Link Scan.Mir.groupWords Scan.Mir.memberWords
    Mir.words177 Mir.words174 Mir.words182 Mir.words180
    "alloc::boxed::iter::<impl core::iter::Iterator for alloc::boxed::\
      Box<tree_store::btree_cursor_range::BtreeCursorRange<\
      u64, ()>>>::next"
    "alloc::boxed::iter::<impl core::iter::DoubleEndedIterator for alloc::boxed::\
      Box<tree_store::btree_cursor_range::BtreeCursorRange<\
      u64, ()>>>::next_back"
    "<tree_store::btree_cursor_range::BtreeCursorRange<u64, ()> as core::iter::\
      Iterator>::next"
    "<tree_store::btree_cursor_range::BtreeCursorRange<u64, ()> as core::iter::\
      DoubleEndedIterator>::next_back" ∧
  Link Scan.Mir.groupSlices Scan.Mir.memberSlices
    Mir.slices177 Mir.slices174 Mir.slices182 Mir.slices180
    "alloc::boxed::iter::<impl core::iter::Iterator for alloc::boxed::\
      Box<tree_store::btree_cursor_range::BtreeCursorRange<\
      &[u8], ()>>>::next"
    "alloc::boxed::iter::<impl core::iter::DoubleEndedIterator for alloc::boxed::\
      Box<tree_store::btree_cursor_range::BtreeCursorRange<\
      &[u8], ()>>>::next_back"
    "<tree_store::btree_cursor_range::BtreeCursorRange<&[u8], ()> as core::iter::\
      Iterator>::next"
    "<tree_store::btree_cursor_range::BtreeCursorRange<&[u8], ()> as core::iter::\
      DoubleEndedIterator>::next_back" ∧
  Scan.Mir.valueWidth .entry 2 = true ∧ Scan.Mir.valueWidth .descend 8 = true

variable {f : Bool}

-- The same page, range and handle initialize the child that receives
-- the caller's plan. It can be dropped without a single advance.
def Visit (g : Scan.Guard) (bs : Bytes) (ds : List Scan.Side) : Group f → Prop
  | .leaf key n _ => Inline pool (embedded f g bs) key 0 n ds
  | .branch i _ _ _ _ => Walk i .unbounded .unbounded (members pool) ds

def outer := Data.fields [handle, resolver, transaction, unit, unit, unit]

def outerCall : Scan.Side → Service
  | .front => .outerNext
  | .back => .outerBack

def ordinary : Scan.Side → Method
  | .front => .outerNext
  | .back => .outerBack

def retained : Scan.Side → Method
  | .front => .ownedOuterNext
  | .back => .ownedOuterBack

def Pair (d : Scan.Side) (raw : Data) (calls : List TableApi.Event) (out lasting : Data)
    (leases : List TableApi.Event) :=
  Run (ordinary d) [outer] (⟨forward d, [handle], raw⟩ :: calls) out ∧
  Run (retained d) [persistent outer] (⟨outerCall d, [outer], out⟩ :: leases) lasting

def groupCalls (e : Entry) (g : Scan.Guard) (bs : Bytes) (answer : Data) :=
  let r : Snapshot := ⟨g.page, bs⟩
  let span := Data.range g.valueLo g.valueHi
  let v := held g bs
  [get .inlineKey (Scan.Read.receiver g bs) (.bytes e.1),
   get .guardOwned (.bytes e.1) (copied e.1), ⟨.guard, [r.handle, span], v⟩,
   TableApi.retain, get .cloneResolver resolver resolver,
   ⟨.collection, [v, transaction, resolver], answer⟩]

def groupRow (d : Scan.Side) (e : Entry) (g : Scan.Guard) (bs : Bytes)
    (ds : List Scan.Side) (group : Group f) :=
  let read := present (Point.ok (Scan.Read.receiver g bs))
  let k := copied e.1
  let v := initial g bs group
  Constructed g bs e.2 group ∧
    Pair d read (groupCalls e g bs (Point.ok v)) (present (Point.ok (.fields [k, v])))
      (present (Point.ok (.fields [persistent k, persistent v])))
      [TableApi.retain, TableApi.retain] ∧ Visit g bs ds group ∧
    ∀ err, let failed := present (Point.err err)
           Pair d read (groupCalls e g bs (Point.err err)) failed failed []

def groups (decode : Point.Guard → Bytes → Group f)
    (plan : Nat → Entry → List Scan.Side) : Actions where
  stop _ := True
  done d := Pair d absent [] absent absent []
  item n d e g bs := groupRow d e g bs (plan n e) (decode (collectionGuard g bs) e.2)
  fail _ d e :=
    let failed := present (Point.err e)
    Pair d failed [] failed failed []

-- Each successful outer advance consumes a group. Each child call then
-- consumes at most one member or reports exhaustion or a fault. A change
-- of direction never reloads a consumed row at either level. The format
-- service sees the same value guard as from_collection. Equal inline
-- bytes in distinct slots can therefore yield distinct member guards.
-- A subtree read may fail on its first actual seek.
def Nested := ∀ f (i : Image f none) a b, Scan.Legal i.cfg a → Scan.Legal i.cfg b →
  ∀ (decode : Point.Guard → Bytes → Group f) plan ds, Walk i a b (groups decode plan) ds

structure Law : Prop where
  targets : Linked
  opens : Opening
  inlineSteps : InlineLaw
  trees : Values
  traversal : Nested
  releasePages : FreeLaw

end TableProgress.Multi
