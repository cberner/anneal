-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrowDispatch
import AllocFailure

namespace MVCC.AllocStop
open FileGrowth PublicMap Reclaim Pages

-- No page choice or final bitmap is needed to witness the first
-- failed search or to propagate a growth error.
structure Request where
  format : Format
  initial : Layout
  bytes : Nat
  method : PoolFrames.Method
  bits : BitmapOps.Grid
  hints : RegionScan.Plan

def Request.order (a : Request) := GrantSize.order a.format.size a.bytes

structure Ready (a : Request) : Prop where
  fits : GrowRun.Fits a.format a.initial a.order
  stride : LayoutMath.row a.format a.format.capacity < GrowMath.word
  exhausted : RegionScan.Ready a.bits a.order none a.hints

-- Tag only the failing operation. The storage payload and any
-- changes to the underlying file are outside this projection.
def tag : GrowOps.Failure → Nat
  | .resize => 0
  | .sync => 1

def Request.began (a : Request) (e : GrowOps.Failure) {M} (t : AllocEntry.Stack M) :=
  AllocFailure.Began (ClaimGrid.geometry a.format) a.bytes a.method .grow (tag e) t

def Request.nested (a : Request) (e : GrowOps.Failure) {M N}
    (s : LayoutStack.Stack M N) (value : LayoutOps.Built) :=
  LayoutStack.Entered a.format a.initial a.order (some e) s value

structure Stopped (a : Request) (e : GrowOps.Failure) (log : RegionCalls.Log) : Prop where
  search : RegionCalls.Seen a.bits (GrantFrames.low a.method) a.order none a.hints log
  full : ∀ z, TakePlan.Full a.bits z a.order
  available : ∃ (t : AllocEntry.Stack (ReplayDevice.Tracked AllocCells.State))
    (s : LayoutStack.Sample) (value : LayoutOps.Built), a.began e t ∧ a.nested e s value
  effect : ∀ M N P (t : AllocEntry.Stack M) (s : LayoutStack.Stack N P) value,
    a.began e t → a.nested e s value →
      AllocFailure.Report (ClaimGrid.geometry a.format) a.bytes a.method .grow (tag e) t ∧
      LayoutStack.Result a.format a.initial a.order (some e) s value ∧
      ∀ other, a.nested other s value → other = e

-- When storage.write fails, the bitmap claim has already taken
-- place. There is no returned PageMut or claim about a later
-- rollback of the storage service.
structure Reserved (h : Work) (x : MemoryOps.State) (a : GrantImage.Job)
    (b : BitmapOps.Grid) (pool : Pool) : Prop where
  issued : BitmapPool.Issue (x.arena h) x.bitmap a.p b pool
  fresh : Fresh h.disk.arena.store a.p
  notTracked : a.p ∉ h.ledger.members
  checked : ∀ e, AllocFailure.Checked a.layout a.bytes a.method (.write a.p a.grow) e

def Law :=
  (∀ a, Ready a → ∀ e, ∃ log, Stopped a e log) ∧
  ∀ f h x a b pool, GrantImage.Input f h x a b pool → Reserved h x a b pool

end MVCC.AllocStop
