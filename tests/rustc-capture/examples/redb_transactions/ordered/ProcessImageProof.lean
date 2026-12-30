-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProcessImageClient
import ProcessDeviceProof

namespace MVCC.ProcessImage
open ProcessLines

theorem law : Law := by
  constructor
  · intro s lo hi data
    obtain ⟨copy, a⟩ := (QueueDevice.law.1 data lo hi).available
    obtain ⟨rows, b⟩ := inputs s (selected lo hi data)
    obtain ⟨process, c⟩ := (ProcessDevice.law s lo hi data).available
    exact ⟨⟨copy, rows, process⟩, a, b, c⟩
  intro s lo hi data M C W i start
  have snapshot := QueueDevice.law.1 data lo hi
  have worker := ProcessDevice.law s lo hi data
  obtain ⟨range, used⟩ := snapshot.records
  obtain ⟨process, path⟩ := worker.records
  obtain ⟨ts, copied, reads⟩ := lines start.copied
  let t : ProcessFrames.Stack := ⟨process, range, ts⟩
  have input : ProcessFrames.Bound s lo hi (selected lo hi data) t := ⟨path, used, reads⟩
  have seen := ProcessFrames.seen input
  have caller := worker.bound W _ start.worker _ path
  have scan := snapshot.bound M _ start.range _ used
  refine ⟨⟨t, scan, copied, caller, input, seen, ?_⟩, ?_⟩
  · intro read frame before
    apply caller.checked.effect _ read ProcessFrames.relevant ProcessFrames.step
      (fun z => z = ProcessFrames.finish s (selected lo hi data)) frame
    rw [before]
    exact seen.effect
  · intro other a b src again
    have query := DeviceCall.Client.outcome (ProcessDevice.law other a b src) again.worker
    have same := congrArg ProcessDevice.State.queried (query.2.symm.trans caller.result.2)
    change some (a, b) = some (lo, hi) at same
    have second := DeviceCall.Client.outcome (QueueDevice.law.1 src a b) again.range
    have rows := QueueDevice.Cell.rows.inj (second.1.symm.trans scan.result.1)
    exact ⟨congrArg Prod.fst (Option.some.inj same), congrArg Prod.snd (Option.some.inj same), rows⟩

namespace Client
open ProcessLines.Client (pool)

def changed : QueueDevice.Data :=
  [⟨⟨9, 0⟩, [5, 3]⟩, ⟨⟨10, 0⟩, [8]⟩]

-- This permutation preserves the kept vector, the released pages,
-- both transaction ids and the number of turns.
theorem sameResult :
    let a := result pool (selected 9 11 ProcessFrames.Client.data)
    let b := result pool (selected 9 11 changed)
    a.kept = b.kept ∧ a.released = b.released := ⟨rfl, rfl⟩

theorem reordered (M C W) (i : Calls M C W)
    (start : Started pool 9 11 ProcessFrames.Client.data i) :
    ¬Started pool 9 11 changed i := by
  intro other
  cases ((law.2 _ _ _ _ _ _ _ i start).2 _ _ _ _ other).2.2

end Client
end MVCC.ProcessImage
