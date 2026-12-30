-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReleaseImageClient
import ReleaseLiveProof
import TagImageProof
import LockImageProof
import EntryImageProof

namespace MVCC.ReleaseImage
open ReleaseLive

variable {M N E : Type} {i : Calls M N E} {n k : Nat}

theorem available (small : n + k < 18446744073709551615) :
    ∃ i : Sample, Started i n k := by
  obtain ⟨_, guard⟩ := TagImage.available _ ReaderRun.Client.release
  obtain ⟨_, tracker⟩ := TagImage.available _ ReaderRun.Client.freed
  obtain ⟨_, locks⟩ := (LockImage.law .release n k trivial).1.mpr small
  obtain ⟨_, entry⟩ := EntryImage.available (n + k)
  exact ⟨⟨_, _, _, _⟩, guard, tracker, locks, entry⟩

theorem bound (start : Started i n k) {t} (used : UsesAll t n k) : Bound i n k t := by
  have links := Links.law.allTxReadMir
  have exits := ReaderRun.law.2.2.2.2.2.2.2.2
  have freed := (release n k).2 t used
  have locks := LockImage.matchCall start.locks trivial used.locks
  have entry := EntryImage.bound start.entry used.entry
  exact ⟨TagImage.bound links.link_guardDrop exits.1 start.owner freed.destructor,
    TagImage.bound links.link_deallocate exits.2 start.tracker freed.deallocation,
    locks, entry, congrArg LockRun.Report.unlocked locks.result, entry.removed, freed⟩

theorem law (driver : LiveDriver.Law) : Law := by
  refine ⟨fun _ _ => ⟨fun ⟨_, h⟩ => h.locks.initial rfl, available⟩, ?_, ?_⟩
  · intro M N E i n k start
    obtain ⟨_, used⟩ := (release n k).1
    exact ⟨⟨_, bound start used⟩, fun _ => bound start⟩
  intro f x s index g h ready owned mem y n k
  have localCall := ((driver f).2 x s ready).1 y s
  refine ⟨fun more => localCall _ ⟨owned, mem, rfl, rfl, more⟩, ?_⟩
  intro last M N E i start
  obtain ⟨t, used⟩ := (release n k).1
  exact ⟨t, bound start used, localCall _ ⟨owned, mem, rfl, rfl, last, used⟩⟩

end MVCC.ReleaseImage
