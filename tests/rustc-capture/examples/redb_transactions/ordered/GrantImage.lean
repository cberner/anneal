-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageWord
import AllocEntry
import PageEvents

namespace MVCC.GrantImage
open PublicMap Reclaim Pages
open MemoryOps (State)
open PageTracking (Policy)

-- The selection has no order field. Its index is the result of
-- the buddy search at the order calculated from the request.
structure Job where
  layout : AllocCells.Geometry
  bytes : Nat
  region : Nat
  index : Nat
  method : PoolFrames.Method
  grow : Bool

def Job.key (a : Job) :=
  PageWord.select a.layout a.bytes a.region a.index

def Job.p (a : Job) := TableBytes.number a.key

def Job.stack (a : Job) {M} (t : AllocEntry.Stack M) :=
  AllocEntry.Began a.layout a.bytes a.p a.method a.grow t

def insert (p : Nat) : Policy → Policy
  | .track xs => .track (p :: xs)
  | other => other

structure Input (f : File) (h : Work) (x : State) (a : Job)
    (b : BitmapOps.Grid) (pool : Pool) : Prop where
  same : a.layout.size = f.size
  located : PageWord.Located a.layout a.bytes a.region a.index
  writer : ∃ now id, Sound (api f).config now id h
  aligned : MemoryOps.Aligned (api f).config h x
  active : x.user ≠ .closed
  search : GrantFrames.Ready h.disk.arena.store x.bitmap a.grow
    (GrantFrames.low a.method) a.p b pool

-- Check every returning execution against the same caller, tracker
-- and allocator records. Only the cache version and the bytes written
-- to the delivered extent remain to form a PageEvents.Apply step.
structure Report (f : File) (h : Work) (x : State) (a : Job)
    (b : BitmapOps.Grid) (pool : Pool) (u : GrantFrames.Stack) : Prop where
  method : u.allocation.method = a.method
  grow : u.allocation.grow = a.grow
  bound : GrantFrames.Bound h x a.p b pool u
  allocator : GrantFrames.Seen h x a.p b pool u
  helper : AllocRun.Checked a.layout a.bytes a.p (GrantFrames.low a.method) a.grow
  available : ∃ t : AllocEntry.Stack (ReplayDevice.Tracked AllocCells.State), a.stack t
  checked : ∀ M (t : AllocEntry.Stack M), a.stack t →
    AllocEntry.Checked a.layout a.bytes a.p u.allocation t
  updated : u.allocation.result x true a.p = some (insert a.p x.user)
  absent : Shards.has x.privateSet a.p = false
  recorded : ReaderFrames.Completed u.allocation.record (ShardFrames.record a.p)
    x.privateSet (Shards.insert x.privateSet a.p)
  grant : GrantFrames.Grant a.method h x a.p b pool (insert a.p x.user)
  fresh : Fresh h.disk.arena.store a.p
  apart : ∀ q, Live h.disk.arena.store q → Buddy.Fits a.layout.layout (page q) →
    Buddy.Apart a.layout.layout (page a.p) (page q)
  apply : ∀ low, a.method = .policy low → ∀ cache,
    PageEvents.Consistent h.disk.arena.store cache → ∀ bs : Spec.Bytes,
    bs.length = capacity f.size a.p →
    PageEvents.Apply f cache h x ⟨a.key, some bs⟩
      (h.issue (api f).config a.p (TableBytes.decode bs) pool)
      (x.issued a.p b pool (insert a.p x.user))

def Law :=
  ∀ f h x a b pool, Input f h x a b pool → ∃ u, Report f h x a b pool u

end MVCC.GrantImage
