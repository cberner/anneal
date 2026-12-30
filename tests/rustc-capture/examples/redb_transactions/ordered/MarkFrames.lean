-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MergeFrames
import PoolFrames
import TypedSteps

namespace MVCC.MarkFrames
open Flow TypedCalls ReaderFrames MirEvidenceBuddyMir BitmapOps
open MemoryOps (State)

def path : Nat → List Nat
  | 0 => [0]
  | n + 1 => 1 :: path n

def first := [Event.call 0 "core::convert::Into::into" [.input 2],
  .call 1 "core::ops::RangeInclusive::<Idx>::new" [.lit 0, .result 0],
  ReclaimCode.iterator 2 (.result 1)]

def lap := [ReclaimCode.next 4 (.result 2), arm 4 1,
  .call 7 "core::ops::IndexMut::index_mut" [member 1 0, payload 4],
  .call 9 "tree_store::page_store::bitmap::BtreeBitmap::clear" [.result 7, .input 3]]

def turns : Nat → List Event
  | 0 => [ReclaimCode.next 4 (.result 2), arm 4 0, .returned unit]
  | n + 1 => lap ++ turns n

-- Keep the actual (order, region) pairs passed to clear. The
-- iterator starts at zero and its upper bound is inclusive.
abbrev Slot := Nat × Nat
abbrev Cursor := Nat × List Slot

def write (region : Nat) : MirView.Service Cursor
  | (i, xs), .call 9 _ [.result 7, .input 3] => some (i + 1, xs ++ [(i, region)])
  | s, _ => some s

def updates (region order : Nat) := (List.range (order + 1)).map fun i => (i, region)

def Marked (region order : Nat) (t : Call) :=
  t.events = first ++ turns (order + 1) ∧
  Completed t (write region) (0, []) (order + 1, updates region order) ∧
  ∀ d r, (d, r) ∈ updates region order ↔ d ≤ order ∧ r = region

-- The regional hint concerns the merged block. Cache invalidation
-- and write cancellation still refer to the original page.
inductive ReleaseEffect where
  | give (page : Nat)
  | hint (region order : Nat)
  | invalidate (page : Nat)
  | cancel (page : Nat)

def helper (p order : Nat) : MirView.Service (List ReleaseEffect)
  | xs, .call 5 _ [.result 4, .field (.input 2) 1, .field (.input 2) 2] =>
    some (xs ++ [.give p])
  | xs, .call 8 _ [.result 7, .result 5, .field (.input 2) 0] =>
    some (xs ++ [.hint (Pages.page p).region order])
  | xs, .call 15 _ [.result 14, .field (.result 10) 0, .result 13] =>
    some (xs ++ [.invalidate p])
  | xs, .call 17 _ [.result 16, .field (.result 10) 0, .result 13] =>
    some (xs ++ [.cancel p])
  | xs, _ => some xs

structure Stack where
  pool : PoolFrames.Release
  region : MergePlan.Region
  localFree : MergeFrames.Log
  mark : Call

structure Bound (x : State) (data : Bool) (p : Nat) (a : Stack) : Prop where
  worker : PoolFrames.Recycle x data a.pool
  region : MergeFrames.Bound a.region x.bitmap (Pages.page p) a.localFree
  hint : Uses body_mark
    (path ((MergePlan.free a.region x.bitmap (Pages.page p)).block.order + 1)) a.mark

structure Seen (x : State) (data : Bool) (p : Nat) (a : Stack) : Prop where
  worker : PoolFrames.Recycled x data p a.pool
  localFree : MergeFrames.Seen a.region x.bitmap (Pages.page p) a.localFree
  joined : ∀ b q, MergeFrames.execute x.bitmap (Pages.page p) a.localFree.steps = some (b, q) →
    q.region = (Pages.page p).region ∧
    Marked q.region q.order a.mark ∧
    Completed a.pool.helper (helper p q.order) []
      [.give p, .hint q.region q.order, .invalidate p, .cancel p]

def Release (x : State) (data : Bool) (p : Nat) (b : Grid) (xs : Pool)
    (t : PageTracking.Policy) :=
  ∃ a q, Bound x data p a ∧ a.pool.result x data p = some t ∧
    MergeFrames.execute x.bitmap (Pages.page p) a.localFree.steps = some (b, q) ∧
    BitmapPool.Contents b xs

def Law :=
  (∀ region order, (∃ t, Uses body_mark (path (order + 1)) t) ∧
    ∀ t, Uses body_mark (path (order + 1)) t → Marked region order t) ∧
  ∀ x data p,
    (∀ a, Bound x data p a → Seen x data p a) ∧
    ∀ b xs t, Release x data p b xs t ↔
      PageTracking.update data false p x.user = some t ∧ MergeFrames.Release x.bitmap p b xs

end MVCC.MarkFrames
