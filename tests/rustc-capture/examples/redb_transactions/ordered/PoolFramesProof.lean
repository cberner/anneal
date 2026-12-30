-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PoolFramesClient
import TrackingFramesProof
import ShardFramesProof

namespace MVCC.PoolFrames
open TypedCalls ReaderFrames
open MemoryOps (State)

theorem entry (m : Method) : Runs m.entry m.outer := by
  cases m with
  | lowest => exact records Links.law.allAllocationMir.link_lowest rfl
  | policy b => cases b <;> exact records Links.law.allAllocationMir.link_allocate rfl

theorem worker (m : Method) : Runs m.worker [0] := by
  cases m with
  | lowest => exact records Links.law.allBuddyMir.link_lowest rfl
  | policy b =>
    cases b with
    | false => exact records Links.law.allBuddyMir.link_allocate rfl
    | true => exact records Links.law.allBuddyMir.link_lowest rfl

theorem helper (grow : Bool) :
    Runs MirEvidenceBuddyMir.body_allocateHelper (path grow) := by
  cases grow <;> exact records Links.law.allBuddyMir.link_allocateHelper rfl

theorem recording (x : Shards.State) (p : Nat) :
    Runs MirEvidenceOwnershipMir.body_record (ShardFrames.add x p) := by
  unfold ShardFrames.add ShardFrames.miss
  cases ShardFrames.marked x p <;> exact records Links.law.allOwnershipMir.link_record rfl

theorem release : Runs MirEvidenceBuddyMir.body_release [] :=
  records Links.law.allBuddyMir.link_release rfl

theorem recycle : Runs MirEvidenceBuddyMir.body_releaseHelper [] :=
  records Links.law.allBuddyMir.link_releaseHelper rfl

theorem reserve {x : State} {data p a} (used : Reserve x data p a) : Issued x data p a := by
  have track := (TrackingFrames.law data true p x.user).2.1 _ used.track
  exact ⟨(entry _).2 _ used.entry, (worker _).2 _ used.worker, (helper _).2 _ used.helper,
    track, track.exact, fun fresh => ((ShardFrames.law _ _).2.2.1 fresh).2 _ used.record⟩

theorem returned {x : State} {data a} (p : Nat) (used : Recycle x data a) :
    Recycled x data p a := by
  have track := (TrackingFrames.law data false p x.user).2.1 _ used.untrack
  exact ⟨release.2 _ used.worker, recycle.2 _ used.helper, track, track.exact⟩

theorem law : Law := by
  intro x data p
  refine ⟨fun _ => reserve, fun _ => returned p, ?_, ?_⟩
  · intro y method grow update
    obtain ⟨u, first⟩ := (entry method).1
    obtain ⟨v, second⟩ := (worker method).1
    obtain ⟨w, third⟩ := (helper grow).1
    obtain ⟨s, track, recorded⟩ := ((TrackingFrames.law _ _ _ _).2.2 y).mp update
    obtain ⟨z, last⟩ := (recording x.privateSet p).1
    exact ⟨⟨method, grow, u, v, w, s, z⟩, ⟨first, second, third, track, last⟩,
      rfl, rfl, recorded⟩
  · intro y
    constructor
    · intro update
      obtain ⟨u, first⟩ := release.1
      obtain ⟨v, second⟩ := recycle.1
      obtain ⟨s, track, recorded⟩ := ((TrackingFrames.law _ _ _ _).2.2 y).mp update
      exact ⟨⟨u, v, s⟩, ⟨first, second, track⟩, recorded⟩
    · rintro ⟨a, used, eq⟩
      exact (returned p used).result.symm.trans eq

end MVCC.PoolFrames
