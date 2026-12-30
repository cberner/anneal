-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimTurns
import ReaderFrames
import BuddyMir

namespace MVCC.TrimRecord
open BitmapOps FileSpace Flow TypedCalls MirEvidenceTrimMir
open Buddy (parent buddy)

-- Both loops in the shrinking arm of resize must check the return
-- of the recursive allocator. In resize_to, block 43 is the call
-- for a shorter last region, after draining any removed regions.
def site (b : Body) (pc : Nat) := (fetch b pc).map Block.edge
def localAt (i : Nat) := Arg.read ⟨i, []⟩
def Sites :=
  site TrimMir.resizeRegions 43 = some (.call TrimMir.resize.path
    [localAt 78, localAt 79] 77 (some 44)) ∧
  site TrimMir.resize 76 = some (.call TrimMir.recordExtent.path
    [localAt 201, localAt 202, localAt 203] 200 (some 77)) ∧
  site TrimMir.resize 77 = some (.switch (localAt 200) [(0, 79)] 78) ∧
  site TrimMir.resize 97 = some (.call TrimMir.recordExtent.path
    [localAt 239, localAt 240, localAt 241] 238 (some 98)) ∧
  site TrimMir.resize 98 = some (.switch (localAt 238) [(0, 100)] 99)

-- Recursion returns before either child is cleared. A left request
-- clears the right sibling, a right request clears the left.
def isLeft (p : M1.Page) := (parent p).index * 2 == p.index
def path (left : Bool) : List Nat := [0, 0, 1, 1, 0, if left then 1 else 0]

inductive Bound (a : Grid) : M1.Page → List Call → Prop where
  | mark {p t} (bit : used a p = false) (worker : Uses body_recordExtent [0, 0, 0] t) :
      Bound a p [t]
  | split {p t ts} (bit : used a p = true)
      (worker : Uses body_recordExtent (path (isLeft p)) t)
      (nested : Bound a (parent p) ts) : Bound a p (t :: ts)

def data (e : Event) :=
  match e with
  | .returned _ => true
  | _ => TrimTurns.calls e

def order := "tree_store::page_store::buddy_allocator::BuddyAllocator::get_order_free_mut"
def bitmap := "tree_store::page_store::bitmap::BtreeBitmap::"

def probe := [
  Event.call 2 order [.input 1, .input 3],
  .call 3 (bitmap ++ "len") [.result 2],
  .call 6 (bitmap ++ "get") [.result 2, .input 2]]

def hit := probe ++ [
  Event.call 31 (bitmap ++ "set") [.result 2, .input 2], .returned (.lit 1)]

def increment (v : Value) := Value.field (.op "AddWithOverflow" [v, .lit 1]) 0
def pair :=
  let even := Value.field (.op "MulWithOverflow" [.result 8, .lit 2]) 0
  Value.op "tuple" [even, increment even]

def branch (left : Bool) := probe ++ [
  Event.call 8 BuddyMir.parent.path [.input 2],
  .call 10 TrimMir.recordExtent.path [.input 1, .result 8, increment (.input 3)],
  .call 12 order [.input 1, .input 3],
  .call (if left then 26 else 28) (bitmap ++ "clear")
    [.result 12, .field pair (if left then 1 else 0)],
  .returned (.lit 1)]

def effect (p : M1.Page) (answer : Option Grid) : MirView.Service Grid
  | _, .call 10 _ _ => answer
  | a, .call 26 _ _ => some (BitmapOps.put a (Buddy.right p.region (parent p).index p.order) false)
  | a, .call 28 _ _ => some (BitmapOps.put a (Buddy.left p.region (parent p).index p.order) false)
  | a, .call 31 _ _ => some (BitmapOps.put a p true)
  | a, _ => some a

inductive Checked (r : MergePlan.Region) (a : Grid) : M1.Page → List Call → Grid → Prop where
  | mark {p b} {t : Call} (fits : MergePlan.Fits r p) (input : t.events.filter data = hit)
      (frame : ReaderFrames.Completed t (effect p none) a b) : Checked r a p [t] b
  | split {p ts b c} {t : Call} (fits : MergePlan.Fits r p)
      (input : t.events.filter data = branch (isLeft p))
      (inner : Checked r a (parent p) ts b)
      (frame : ReaderFrames.Completed t (effect p (some b)) a c) :
      Checked r a p (t :: ts) c

def Law :=
  Sites ∧ ∀ r a p, RegionLimits.Contains r (M1.Page.region p) a →
    (∀ b, Reserve a p b → ∃ ts, Bound a p ts) ∧
    ∀ ts, Bound a p ts → ∃ b, Reserve a p b ∧ Checked r a p ts b ∧
      ∀ other, Reserve a p other → other = b

end MVCC.TrimRecord
