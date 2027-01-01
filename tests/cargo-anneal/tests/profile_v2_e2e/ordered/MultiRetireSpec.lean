-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiEditSpec

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi

-- The page-enumeration service provides each page once. The vector
-- handle accumulates those pages, in order, until ownership moves to
-- from_collection_free_on_drop. Its consumer sees the resulting vector.
def pages := Data.token 32
def readPage (out : Data) := get .allNext pages out

def collect (done : List Data) : List Data → List TableApi.Event → List TableApi.Event
  | [], tail => readPage absent :: tail
  | p :: ps, tail =>
    readPage (present (Point.ok p)) :: event .deferPage [.vector done, p] unit ::
      collect (done ++ [p]) ps tail

def removed (ps : List Data) := Pool.mk ps queue tracker allocator

def unloaded (n : Nat) (k : Data) :=
  Writes .groupRemoveAll [write n, k]
    ([lookupCall .groupErase k absent, resolve, emptyMembers, borrowTx,
      get .newBox boxed boxed] ++ allocate) (Point.ok emptyValue) (write n)

def eraseCalls (k h : Data) (raw : Bytes) (tag : Nat) :=
  [lookupCall .groupErase k (present h), event .makePath [] (.vector []),
   get .collectionValue h (.bytes raw), get .collectionType (.bytes raw) (.tagged tag [])]

def retireArgs (h vec : Data) := [h, vec, queue, tracker, transaction, allocator]

def sizeCalls (h : Data) (raw : Bytes) (n : Nat) :=
  [get .collectionValue h (.bytes raw), get .collectionSize (.bytes raw) (.word n)]

def finish (h : Data) (raw : Bytes) (n : Nat) (calls : List TableApi.Event) :=
  sizeCalls h raw n ++ [get .cloneTx queue queue, get .cloneTx tracker tracker,
    borrowTx, get .cloneAllocator allocator allocator] ++ calls

def retireCalls (h : Data) (raw : Bytes) (n tag : Nat) :=
  sizeCalls h raw n ++ [get .collectionValue h (.bytes raw),
    get .collectionType (.bytes raw) (.tagged tag [])]

variable {f : Bool}

def RetireLeaf (n : Nat) (k : Data) (g : Scan.Guard) (bs raw : Bytes)
    (f : Bool) (key : Nat → Data) (m : Nat) :=
  let l := embedded f g bs
  let w := window l 0 m
  let h := l.collection
  let out := values pool (inlineState w) m
  let calls := retireCalls h raw m 0 ++ [width f, event .newLeafKeys (leafInputs l) w,
    get .inlineCount w (.word m)] ++ allocate
  Writes .groupRemoveAll [write n, k] (eraseCalls k h raw 0 ++ finish h raw m calls)
    (Point.ok out) (write (n-m)) ∧
  Run .retireGroup (retireArgs h (.vector [])) calls (Point.ok out) ∧
  ∀ ds, Inline pool l key 0 m ds

def allPages (f : Bool) (k h : Data) (raw : Bytes) (r : Data) (sum m : Nat) :=
  eraseCalls k h raw 1 ++ [get .collectionValue h (.bytes raw),
   get .collectionRoot (.bytes raw) (.fields [r, .word sum, .word m]), width f, resolve,
   event .allPages [r, fixed f, resolver, .tagged 0 []] pages]

def retiredCalls (h : Data) (raw : Bytes) (r : Data) (sum m : Nat) :=
  retireCalls h raw m 1 ++ [get .collectionValue h (.bytes raw),
    get .collectionRoot (.bytes raw) (.fields [r, .word sum, .word m]), resolve,
    event .membersFromBounds [unbounded, unbounded, present r, resolver, .tagged 0 []]
      (Point.ok boxed), get .newBox boxed boxed]

def RetireTree (n : Nat) (k h : Data) (raw : Bytes) (i : Image f (some 0))
    (t : View) (sum : Nat) (p : Data) (ps : List Data) :=
  let r := TreeFlow.num t.root
  let m := (i.rows .unbounded .unbounded).length
  let out := values (removed (p :: ps)) subtree m
  Writes .groupRemoveAll [write n, k]
    (allPages f k h raw r sum m ++ collect [] (p :: ps) (finish h raw m (retiredCalls h raw r sum m)))
    (Point.ok out) (write (n-m)) ∧
  Run .retireGroup (retireArgs h (.vector (p :: ps))) (retiredCalls h raw r sum m)
    (Point.ok out) ∧
  ∀ ds, Walk i .unbounded .unbounded (members (removed (p :: ps))) ds

def Removed (n : Nat) (k : Data) (g : Scan.Guard) (bs raw : Bytes) : Group f → Prop
  | .leaf key m _ => RetireLeaf n k g bs raw f key m
  | .branch i t sum _ _ => ∀ p ps, RetireTree n k (held g bs) raw i t sum p ps

end TableProgress.Multi.Map
