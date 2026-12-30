-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AllocStop
import GrowDispatchClient

namespace MVCC.AllocStop.Client
open GrowDispatch.Client (format plan taken next)
open GrantFrames.Client (begin init)

def failed : Request :=
  ⟨format, ⟨1, 0⟩, 65, .policy false, init.bitmap, RegionScan.Client.noHint⟩

theorem ready : Ready failed := by
  obtain ⟨hints, input⟩ := GrowDispatch.Client.ready (.policy false)
  exact ⟨input.fits, input.stride, RegionScan.Client.exhausted _⟩

theorem interrupted (law : Law) :
    ∃ (t : AllocEntry.Stack (ReplayDevice.Tracked AllocCells.State))
      (s : LayoutStack.Sample) (value : LayoutOps.Built),
      failed.began .sync t ∧ failed.nested .sync s value ∧
      (s.parent.view.read s.parent.input.after).effects =
        [.sync, .resize 448, .calculate 256 format] ∧
      ¬ failed.nested .resize s value := by
  obtain ⟨_, stop⟩ := law.1 _ ready .sync
  obtain ⟨t, s, value, before, child⟩ := stop.available
  obtain ⟨_, read, check⟩ := stop.effect _ _ _ t s value before child
  have past := read.parent
  rw [read.same.2] at past
  have order : failed.order = 1 := by decide
  rw [order] at past
  change _ = GrowRun.calls format (FileGrowth.after format ⟨1, 0⟩ 1)
    (FileGrowth.target format ⟨1, 0⟩ 1 * format.size) _ at past
  refine ⟨t, s, value, before, child, past, ?_⟩
  intro changed
  cases check .resize changed

theorem afterGrant (law : Law) (success : GrowDispatch.Law) :
    ∃ hints, Reserved begin init (plan .lowest hints).job taken [] ∧
      BitmapOps.used taken (Pages.page next) = true := by
  obtain ⟨hints, input⟩ := GrowDispatch.Client.ready .lowest
  obtain ⟨_, done⟩ := success _ _ _ _ _ _ input
  exact ⟨hints, law.2 _ _ _ _ _ _ done.prepared, BitmapOps.same _ _ _⟩

end MVCC.AllocStop.Client
