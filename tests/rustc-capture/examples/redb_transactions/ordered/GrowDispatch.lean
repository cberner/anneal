-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ClaimGrid
import LayoutStack
import GrantImage

namespace MVCC.GrowDispatch
open FileGrowth PublicMap Reclaim DeviceCall ExtendGrid

structure Plan where
  format : Format
  initial : Layout
  bytes : Nat
  region : Nat
  index : Nat
  method : PoolFrames.Method
  active : BitmapOps.Grid
  hints : RegionScan.Plan

namespace Plan

def order (a : Plan) := GrantSize.order a.format.size a.bytes
def page (a : Plan) : M1.Page := ⟨a.region, a.index, a.order⟩
def final (a : Plan) := after a.format a.initial a.order

def job (a : Plan) : GrantImage.Job :=
  ⟨ClaimGrid.geometry a.format, a.bytes, a.region, a.index, a.method, true⟩

def grow (a : Plan) (e : GrowOps.Reply) := GrowRun.request a.format a.initial a.order e

-- The stride uses capacity. The order bitmaps of the last
-- region use its populated length instead.
def selected (a : Plan) : MergePlan.Region :=
  let width := if a.region < a.final.full then a.format.capacity else a.final.tail
  ⟨width, a.format.capacity, a.format.capacity.log2⟩

end Plan

-- Supply the individual free_inner and bitmap inputs. Growth, the
-- page number bounds and the grant to the caller are conclusions.
structure Input (f : File) (h : Work) (x : MemoryOps.State) (a : Plan)
    (b : BitmapOps.Grid) (pool : Pool) : Prop where
  same : a.format.size = f.size
  fits : GrowRun.Fits a.format a.initial a.order
  stride : LayoutMath.row a.format a.format.capacity < GrowMath.word
  writer : ∃ now id, Sound (api f).config now id h
  linked : MemoryOps.Aligned (api f).config h x
  openSet : x.user ≠ .closed
  live : Held a.format h.disk.arena.store (a.initial.slots a.format)
  old : Below a.format x.bitmap (a.initial.slots a.format)
  full : ∀ z, TakePlan.Full x.bitmap z a.order
  steps : Steps a.format x.bitmap (a.initial.slots a.format)
    a.active (a.final.slots a.format)
  retry : GrantFrames.Retry a.active (GrantFrames.low a.method) a.page b pool
    a.hints a.selected

-- The same order occurs between the two searches in allocate_helper
-- and at entry to grow. A failing storage reply cannot witness this
-- return, even with new records for its resize and sync_file.
structure Paired (a : Plan) {M N} (t : AllocEntry.Stack M)
    (i : Invocation N GrowOps.State) : Prop where
  parent : (t.helper.view.read t.helper.input.after).effects =
    AllocRun.effects a.job.layout a.bytes a.job.p (GrantFrames.low a.method) true
  child : (i.view.read i.input.after).effects =
    GrowRun.calls a.format a.final (target a.format a.initial a.order * a.format.size) none
  installed : (i.view.read i.input.after).locals 0 = .reply none
  unique : ∀ e, Started (a.grow e) i → e = none
  returned : AllocEntry.result t.entry = .ok (AllocCells.value a.job.layout a.job.p)

structure Report (f : File) (h : Work) (x : MemoryOps.State) (a : Plan)
    (b : BitmapOps.Grid) (pool : Pool) (u : GrantFrames.Stack) : Prop where
  checked : Valid (a.grow none)
  layout : LayoutStack.Checked a.format a.initial a.order
  expanded : Expanded a.format a.initial a.order
  growth : Grown a.format h.disk.arena.store x.bitmap (a.initial.slots a.format)
    a.active (a.final.slots a.format)
  selection : ClaimGrid.Checked a.format a.final a.active b a.page
  decoded : Pages.page a.job.p = a.page
  prepared : GrantImage.Input f h x a.job b pool
  grant : GrantImage.Report f h x a.job b pool u
  same : u.active = a.active ∧ u.success.hints = a.hints ∧ u.winner.region = a.selected
  calls : ∀ M N (t : AllocEntry.Stack M) (i : Invocation N GrowOps.State),
    a.job.stack t → Started (a.grow none) i → Paired a t i
  nested : ∀ M N P (t : AllocEntry.Stack M) (s : LayoutStack.Stack N P) value,
    a.job.stack t → LayoutStack.Entered a.format a.initial a.order none s value →
      Paired a t s.parent ∧ LayoutStack.Result a.format a.initial a.order none s value

def Law :=
  ∀ f h x a b pool, Input f h x a b pool → ∃ u, Report f h x a b pool u

end MVCC.GrowDispatch
