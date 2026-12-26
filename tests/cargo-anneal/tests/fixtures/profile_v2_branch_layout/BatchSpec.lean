-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafActionSpec

namespace TreeFlow.Rebuild
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget LeafCall

def advance (x : Slot) := if x.found then x.i + 1 else x.i
def push (kv : Entry) :=
  Event.call Site.pushPair [leafBuilder, .bytes kv.1, .bytes kv.2] unit

def collect (a : Source) : Nat → List Entry → List Event
  | _, [] => []
  | i, x :: xs => atEntry a i x :: key x :: val x :: push x :: collect a (i + 1) xs

def feed (a : Source) (x : Slot) (l r : List Entry) :=
  collect a 0 l ++
    if x.i = n a then [count a, push (a.k, a.v)]
    else push (a.k, a.v) :: (collect a (advance x) r ++ [count a])

def head (a : Source) :=
  [count a, kw a, vw a, newLeaf a.c (n a + 1), count a]

def values (a : Source) (x : Slot) :=
  [(1, helper a.c), (2, old a), (4, .bytes a.k), (5, .bytes a.v), (13, rd a),
    (19, .word x.i), (20, boolean x.found), (348, leafBuilder)]

def loop (a : Source) (x : Slot) (i : Nat) :=
  Dispatch.pack (values a x ++ [(362, .range i (n a))])

def inLoop (a : Source) (x : Slot) (r : Result) (i : Nat) :=
  Run body_102 (success r.arg) 180 (loop a x i)

def after (a : Source) (x : Slot) (r : Result) :=
  Run body_102 (success r.arg) 202 (Dispatch.pack (values a x))

def opening (a : Source) (x : Slot) (kv : Entry) (l ys : List Entry) :=
  x.checkedAll a kv ++ (head a ++ feed a x l ys)

end TreeFlow.Rebuild

namespace TreeFlow.Rebuild
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget LeafCall

def retire (a : Source) (x : Slot) :=
  let own := Event.call Site.uncommitted [allocator a.c, num a.p] (boolean x.own)
  let shared := Event.call Site.share [old a] (.bytes a.page)
  let free := Event.call Site.free [allocator a.c, num a.p, tracking] unit
  let span := Data.range (lo a x.i) (hi a x.i)
  let saved := Event.call Site.sharedValue [.bytes a.page, span] (guard 11)
  number a :: if x.found then
    range a x.i :: own :: if x.own then [shared, free, saved]
    else [deferred a, borrowed a x.i]
  else [released a.c a.p]

def see (a : Source) (q : Page) (bs : Bytes) : List Event :=
  [.call Site.writtenMemory [writable q] (.page bs), kw a, vw a,
   .call Site.newLeafView [.page bs, width a.c.keyWidth, width a.c.valueWidth] (view a.c bs)]

def guarded (a : Source) (q : Page) (bs : Bytes) (i : Nat) :=
  let off := LeafEdit.valueAt a.c bs i
  see a q bs ++
    [Event.call Site.valueOffset [view a.c bs, .word i] (present (.word off)),
     newGuard q off a.v.length]

def divide (c : Config) (xs : List Entry) :=
  1 < xs.length ∧ (c.pageSize < leafSize c xs ∨ 65535 < xs.length)

def checkSplit (a : Source) (xs : List Entry) :=
  Event.call Site.splitLeafTest [leafBuilder] (.test (divide a.c xs))

def built (q : Page) := Event.call Site.builtNumber [writable q] (num q)

def single (a : Source) (x : Slot) (xs : List Entry) (q : Page) (bs : Bytes) :=
  [checkSplit a xs, Event.call Site.buildLeaf [leafBuilder] (success (writable q))] ++
    retire a x ++ [built q] ++ guarded a q bs x.i

def result (x : Slot) (q : Page) (extra : Option (Bytes × Child)) : Result :=
  ⟨(q, stale), extra, guard 0, x.prev⟩

def sibling (p q : Page) (sep : Bytes) :=
  Event.call Site.splitLeaf [leafBuilder] (success
    (.fields [writable p, .bytes sep, writable q]))

def split (a : Source) (x : Slot) (xs : List Entry) (p q : Page) (sep l r : Bytes) :=
  let j := LeafEdit.count l
  let own := Event.call Site.ownBytes [.bytes sep] (.bytes sep)
  let count := Event.call Site.pairCount [view a.c l] (.word j)
  [checkSplit a xs, sibling p q sep, own] ++ retire a x ++ [built p, built q] ++
    see a p l ++ [count] ++
    if x.i < j then guarded a p l x.i else guarded a q r (x.i - j)

end TreeFlow.Rebuild
