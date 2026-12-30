-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlushCallsClient
import FlushPagesProof
import SubmitCallsProof

namespace MVCC.FlushCalls
open Reclaim Isolation PublicMap
open GuardOps (State)

variable {f : File} {x : State} {s : ServiceOps.State} {a : Input} {m : Durability}

theorem writer {w root slot j t recorded}
    (call : WriteDirectory.Call f x w s root slot j t recorded) : x.active w := by
  cases call with
  | close _ live _ _ _ _ _ => exact live

theorem cutoff {quick failed stack} (ready : PublicDriver.Ready f x s)
    (call : a.User f x s)
    (calls : SubmitCalls.Seen quick x.restoredId.isSome (.worker m failed) stack) :
    Cutoff x a m stack := by
  have origin := (ready.valid.writer _ (writer call)).origin
  have id : x.restoredId.getD x.now = x.source.id := by
    cases mark : x.restoredId with
    | none =>
      rw [mark] at origin
      exact congrArg Snapshot.id (Eq.symm origin)
    | some i => rw [mark] at origin; exact origin
  refine ⟨calls.purged _ rfl, id, ?_⟩
  intro raw data system loaded p k entry
  rw [loaded.user.2 p, id, QueueIndex.expected]
  change QueueIndex.retired (a.world x).disk .data p = _ at entry
  rw [entry, Option.bind_some]
  change (if x.source.id < k.id then none else
    match m with
    | .immediate => some k
    | .deferred => if x.window.durable < k.id then some (⟨k.id, 0⟩ : Reclaim.Key) else none
    ).toList = _
  split
  · rfl
  · cases m with
    | immediate => rfl
    | deferred =>
      change (if x.window.durable < k.id then some (⟨k.id, 0⟩ : Reclaim.Key) else none).toList =
        if x.window.durable < k.id then [⟨k.id, 0⟩] else []
      split <;> rfl

theorem full (saved : DraftPages.Saved f x a.root a.binding a.work)
    (system : a.SystemBatch f x s m) : a.Full f x s m := by
  have checked := FlushPages.law _ _ _ _ _ system.loaded
  exact (checked.2 _ _ _ _ _ system).2 saved

theorem law (drafts : DraftPages.Law) : Law := by
  intro f x s a m quick failed stack ready tracked user system op
  have saved := ((drafts f).2 _ _ ready tracked).2 _ _ _ _ _ _ user
  exact ⟨full saved system, cutoff ready user (SubmitCalls.seen op),
    SweepRecords.seen system.scan, system.scan.read⟩

end MVCC.FlushCalls
