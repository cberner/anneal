-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageCalls
import RegionCalls

namespace MVCC.GrantFrames
open Pages Reclaim
open MemoryOps (State)
open PageTracking (Policy update)

def low : PoolFrames.Method → Bool
  | .policy b => b
  | .lowest => true

structure Search where
  hints : RegionScan.Plan
  calls : RegionCalls.Log

structure Stack where
  allocation : PoolFrames.Issue
  first : Option Search
  active : BitmapOps.Grid
  success : Search
  winner : Candidate.Log

def Initial (bits : BitmapOps.Grid) (policy : Bool) (order : Nat) : Bool → Option Search → Prop
  | true, some t => RegionCalls.Bound bits policy order none t.hints t.calls
  | false, none => True
  | _, _ => False

def result (p : Nat) := some ((page p).region, (page p).index)

-- On growth the first search must fail on the old bitmap. The
-- successful search and the nested allocator must use the same
-- policy, grid, region and order, with no intervening growth.
structure Bound (h : Work) (x : State) (p : Nat) (b : BitmapOps.Grid) (pool : Pool)
    (a : Stack) : Prop where
  entry : PoolFrames.Reserve x true p a.allocation
  first : Initial x.bitmap (low a.allocation.method) (page p).order a.allocation.grow a.first
  growth : Reservation.Grow h.disk.arena.store x.bitmap a.allocation.grow a.active
  success : RegionCalls.Bound a.active (low a.allocation.method) (page p).order
    (result p) a.success.hints a.success.calls
  claim : Candidate.Bound a.active (low a.allocation.method) (page p) b a.winner
  pool : BitmapPool.Contents b pool

def Grant (method : PoolFrames.Method) (h : Work) (x : State) (p : Nat)
    (b : BitmapOps.Grid) (pool : Pool) (t : Policy) :=
  ∃ a, Bound h x p b pool a ∧ a.allocation.method = method ∧
    a.allocation.result x true p = some t

def Exhausted (bits : BitmapOps.Grid) (policy : Bool) (order : Nat) : Bool → Option Search → Prop
  | true, some t => RegionCalls.Seen bits policy order none t.hints t.calls
  | false, none => True
  | _, _ => False

def Needed (bits : BitmapOps.Grid) (order : Nat) (grow : Bool) :=
  grow = true → ∀ z, TakePlan.Full bits z order

def Retry (active : BitmapOps.Grid) (policy : Bool) (p : M1.Page) (b : BitmapOps.Grid)
    (pool : Pool) (hints : RegionScan.Plan) (r : MergePlan.Region) :=
  RegionScan.Ready active p.order (some p.region) hints ∧
  Candidate.InRegion r active policy p b ∧ BitmapPool.Contents b pool

def Ready (s : Store) (bits : BitmapOps.Grid) (grow policy : Bool)
    (p : Nat) (b : BitmapOps.Grid) (pool : Pool) :=
  Needed bits (page p).order grow ∧ ∃ active hints,
    Reservation.Grow s bits grow active ∧ ∃ r, Retry active policy (page p) b pool hints r

-- Both policies use the first region in which any block fits. Within
-- that region only alloc_lowest promises the least physical address.
def First (active : BitmapOps.Grid) (policy : Bool) (p : M1.Page) :=
  ∀ q : M1.Page, p.order ≤ q.order → BitmapOps.used active q = false →
    p.region ≤ q.region ∧ (policy = true → p.region = q.region → p.start ≤ q.start)

structure Seen (h : Work) (x : State) (p : Nat) (b : BitmapOps.Grid) (pool : Pool)
    (a : Stack) : Prop where
  parent : PoolFrames.Issued x true p a.allocation
  exhausted : Exhausted x.bitmap (low a.allocation.method) (page p).order
    a.allocation.grow a.first
  needed : Needed x.bitmap (page p).order a.allocation.grow
  success : RegionCalls.Seen a.active (low a.allocation.method) (page p).order
    (result p) a.success.hints a.success.calls
  selected : Candidate.Seen a.active (low a.allocation.method) (page p) b a.winner
  earliest : First a.active (low a.allocation.method) (page p)
  bitmap : Reservation.Issue h.disk.arena.store x.bitmap a.allocation.grow
    (low a.allocation.method) p b pool
  returned : MirView.fold (RetryFrames.step (low a.allocation.method) (page p).order)
    (.find (RegionScan.misses a.success.hints.steps) (result p))
    (a.success.calls.retry.events.filter RetryFrames.relevant) = some (.done (some (page p)))

def Law :=
  ∀ h x p b pool,
    (∀ a, Bound h x p b pool a → Seen h x p b pool a) ∧
    (∀ method t, Grant method h x p b pool t →
      BitmapPool.Issue (x.arena h) x.bitmap p b pool ∧
      update true true p x.user = some t ∧ PageCalls.Reserve x p t) ∧
    ∀ method grow t, Ready h.disk.arena.store x.bitmap grow (low method) p b pool →
      update true true p x.user = some t →
      ∃ a, Bound h x p b pool a ∧ a.allocation.method = method ∧
        a.allocation.grow = grow ∧ a.allocation.result x true p = some t

end MVCC.GrantFrames
