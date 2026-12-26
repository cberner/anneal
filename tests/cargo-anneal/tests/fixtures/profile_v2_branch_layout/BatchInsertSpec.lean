-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BatchWriteSpec

namespace TreeFlow.Rebuild
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget LeafCall

def source (x : Slot) (kv : Entry) (l r : List Entry) :=
  l ++ if x.found then kv :: r else r

def update (a : Source) (l r : List Entry) :=
  l ++ (a.k, a.v) :: r

def guardedAt (a : Source) (bs : Bytes) (i : Nat) :=
  i < LeafEdit.count bs ∧ entryAt a.c bs i = (a.k, a.v)

-- The split index is the count read back from the new left page.
-- The guard must address the inserted pair on the selected side.
def onSide (a : Source) (l r : Bytes) (i : Nat) :=
  let j := LeafEdit.count l
  if i < j then guardedAt a l i else guardedAt a r (i - j)

def Created (a : Source) (x : Slot) (kv : Entry) (l r : List Entry)
    (d : Directory) (s : Store) :=
  let xs := update a l r
  let events := opening a x kv l r
  Fit a.c xs ∧ Packed a.c d s xs ∧
    (¬divide a.c xs → ∀ g : Grant, g.Fits a.c d xs →
      let bs := g.image a.c xs
      guardedAt a bs x.i ∧
      Call a x.right (events ++ single a x xs g.p bs) (result x g.p none) ∧
      releasedAfter a.c d s [g.make xs] a.p) ∧
    (divide a.c xs →
      let j := cut xs
      let left := xs.take j
      let right := xs.drop j
      ∀ g h : Grant, g.Fits a.c d left →
        h.Fits a.c (PageLog.advance d (g.make left)) right →
        let u := g.image a.c left
        let v := h.image a.c right
        LeafEdit.count u = j ∧ onSide a u v x.i ∧
        (∀ sep, Call a x.right (events ++ split a x xs g.p h.p sep u v)
          (result x g.p (some (sep, h.p, stale)))) ∧
        releasedAfter a.c d s [g.make left, h.make right] a.p)

-- Search supplies one gap, including comparisons for a replacement
-- whose incoming key may use a different encoding.
def Law : Prop :=
  ∀ a d s x kv l r, Base a d s (source x kv l r) →
    Pairs (source x kv l r) → LeafEdit.gap a.c l r a.k →
    l.length = x.i → x.Build a kv → Created a x kv l r d s

end TreeFlow.Rebuild
