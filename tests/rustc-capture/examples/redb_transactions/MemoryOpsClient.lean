-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MemoryOps
import BitmapPoolClient

namespace MVCC.MemoryOps.Client
open Pages Reclaim BitmapPool.Client

def cfg : Config := ⟨1, Shards.hash, fun _ _ _ _ _ => False⟩
def disk : Disk := ⟨⟨fun _ => none, [pair]⟩, fun _ => none⟩
def start := Work.start disk 1
def init : State := ⟨BitmapPool.Client.initial, [pair], Shards.empty, .track [], [], [], []⟩
def tracked := init.issued 0 split [page 1] (.track [0])
def allocated := start.issue cfg 0 [42] [page 1]
def released := tracked.freed 0 (BitmapOps.put both pair false) [pair] (.track [])

-- Exercise a split, an in-place edit, the tracker's removal and a
-- merge. Repeating the free_if_uncommitted test must now miss.
theorem calls
    (afterSplit : BitmapPool.Contents split [page 1])
    (afterMerge : BitmapPool.Contents released.bitmap [pair]) :
    Run cfg start init ((allocated.write 0 [43]).free 0) released ∧
    (Shards.remove released.privateSet 0).1 = false ∧
    PageTracking.reset tracked.user = some ([0], .track []) ∧
    PageTracking.close released.user = some ([], .closed) := by
  have issue : Call cfg start init allocated tracked none :=
    .issue (data := true) 0 [42] ⟨(roundTrip _).1, afterSplit⟩
      ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩ rfl
  have write : Call cfg allocated tracked (allocated.write 0 [43]) tracked (some 0) :=
    .write 0 [43] .insert true rfl rfl
  have release : Call cfg (allocated.write 0 [43]) tracked
      ((allocated.write 0 [43]).free 0) released (some 0) :=
    .free (data := true) 0 rfl rfl (fun h => by cases h)
      ⟨(roundTrip _).2.1, afterMerge⟩
  exact ⟨.step (.step (.step .nil issue) write) release, rfl, rfl, rfl⟩

end MVCC.MemoryOps.Client
