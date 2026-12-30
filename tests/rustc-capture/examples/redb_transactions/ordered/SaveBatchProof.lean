-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SaveBatchClient
import SaveCounterProof
import ReleaseImageProof
import LivePinsProof

namespace MVCC.SaveBatch
open Reclaim ReaderCounts
open LivePins (other saved)

theorem created {n k} (room : n + k < 18446744073709551615) (own : Bool) :
    Register n k own := by
  have lock := LockImage.law .acquire n k trivial
  exact ⟨lock.1.mpr room, fun _ _ x => (lock.2 _ _ x).1,
    fun _ => (SaveCounter.law n k).1 room⟩

theorem dropped {n k} (room : n + k < 18446744073709551615) : Active n k := by
  refine ⟨ReleaseImage.available room, ?_⟩
  intro M N E i entered
  obtain ⟨t, uses⟩ := (ReleaseLive.release n k).1
  exact ⟨t, ReleaseImage.bound entered uses⟩

theorem settled (n k) : Persistent n k := by
  have valid := (SaveCounter.law n k).2
  refine ⟨valid, EntryImage.available _, ?_⟩
  intro M N i j caller inner
  obtain ⟨t, path⟩ := valid.records
  have bound := valid.bound M i caller t path
  obtain ⟨before, after, _⟩ := bound.result
  rw [before] at inner
  obtain ⟨u, uses⟩ := (DecrementRun.law.1 (n + k)).1
  have entry := EntryImage.bound inner uses
  exact ⟨t, u, bound, entry, entry.entry.trans (congrArg present after.symm)⟩

theorem effects {M} (r : Readers M) (s : Saves M) (base : Nat) (keys : List Nat) :
    Effects r s base keys := by
  have released := LivePins.release r base keys s
  refine ⟨released, ?_, ?_, ?_⟩
  · intro v own x y room
    exact ⟨created room own, (LivePins.newCount s base keys v own r).1,
      (LivePins.create r s base keys v own).2⟩
  · intro name id x y gone fit
    let keep := fun p : Savepoint M => p.persistent || p.name != name
    have eq : active r x id = active r y id + saved id false gone := by
      change r.count id + (saved id false s.live + _) = _
      rw [LivePins.partition s.live keep, Nat.add_right_comm (saved id false _),
        ← Nat.add_assoc]
      rfl
    have same : x.persistent id = y.persistent id := (released.1 name id).1.symm
    refine ⟨⟨eq, same⟩, ?_⟩
    intro d next
    change active r x id + x.persistent id ≤ _ at fit
    rw [eq, same] at fit
    exact dropped (Nat.lt_of_lt_of_le
      (Nat.add_lt_add_right (Nat.add_lt_add_left next (active r y id)) _) fit)
  · intro commit id x y gone
    have eq : x.persistent id = y.persistent id + saved id true gone := by
      change saved id true s.live =
        saved id true ((s.live.filter _).map (s.finish commit)) + _
      rw [LivePins.finish]
      exact LivePins.partition _ _ _ _
    have fixed := (released.2 commit id).1
    exact ⟨⟨congrArg (r.count id + ·) fixed.symm, eq⟩, fun d _ => settled _ _⟩

theorem law : Law :=
  ⟨fun _ => effects, fun x =>
    ⟨effects _ _ _ _, fun _ => rfl, fun _ _ _ _ => rfl,
      fun own => (LivePins.create x.db.readers x.tracker.saves x.window.durable
        (GuardOps.physical x).pending x.current.user own).1⟩⟩

end MVCC.SaveBatch
