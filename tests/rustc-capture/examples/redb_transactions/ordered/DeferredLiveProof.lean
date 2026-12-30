-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeferredLiveClient
import DeferredCallsProof
import BarrierRunProof
import PinLiveProof
import CommitProof
import PublicDriverProof
import FlushCallsProof

namespace MVCC.DeferredLive
open Reclaim Isolation PublicMap Outcome DeferredCalls
open GuardOps (State)

variable {f : File} {x : State} {s out : ServiceOps.State} {a : Input} {r : Deferred}

theorem memory (calls : Seen (a.queue x) a.quick x.restoredId.isSome a.flush.batch.stored a.stack r) :
    Effect a x r := by
  have localFrame := (calls.memory Rows x.db.header a.flush.offered.version).2
  cases r with
  | io | lookup => exact localFrame
  | register pin => cases pin <;> exact localFrame

theorem dispatch (saved : DraftPages.Saved f x a.flush.root a.flush.binding a.flush.work)
    (legal : Legal f x s a out)
    (calls : Seen (a.queue x) a.quick x.restoredId.isSome a.flush.batch.stored a.stack r) :
    PublicDriver.Invoke f x s (a.event r) (a.world x r) out := by
  have full := FlushCalls.full saved legal.system
  have returned := legal.drain
  rw [Input.handoff, calls.decoded] at returned
  apply PublicDriver.Invoke.commit
  apply CloseEvents.Commit.flush legal.user
  cases r with
  | io =>
    have err : out = a.flush.closed := returned
    rw [err]
    exact .io a.flush.batch a.quick legal.mode full
  | lookup => exact .lookup a.flush.batch a.quick legal.mode full returned
  | register pin => exact .register a.flush.batch a.quick pin legal.mode full returned

theorem failed (a : Input) (x : State) (r : Deferred) :
    (a.world x r).db.invalid = (x.db.invalid || (branch r).failed) := by
  cases r with
  | io | lookup => rfl
  | register pin => cases pin <;> rfl

theorem metadata {b : Flush} {t : ServiceOps.State}
    (sent : QueueJournal.Sent x b t (.normal .deferred)) :
    t.alloc.metadata = b.deferred.initial ++ b.deferred.added := by
  cases sent with
  | deferred feed rows eq _ delivered _ =>
    obtain ⟨initial, added, _⟩ := QueueStore.diverted delivered
    rw [initial, added, ← eq]
    rfl

theorem extraction (writes : WriteDirectory.Law) (ready : PublicDriver.Ready f x s)
    (legal : Legal f x s a out)
    (full : a.flush.Full f x s .deferred) : Extraction f x s a := by
  have active := FlushCalls.writer legal.user
  have linked := ready.service (ready.valid.writer _ active).issued.2.2.2.2
  have dir := (writes _ _ _ _ _ _ _ _ _ ready.valid ready.service
    (ready.roots.draft _ active) legal.user).2
  obtain ⟨data, next, _⟩ := dir.flush ready.valid linked
  have ok := (data.stable (PublicMap.laws f) ready.valid).1
  have eligible := (NativeSweep.full (full.scan.supply next)).2
  obtain ⟨_, align, _, absent⟩ := ServiceOps.Run.refine full.finish.operations ok.ready
    ok.sound next.aligned next.current eligible
  have test := QueueJournal.predicate (x := a.flush.world x) (b := a.flush.batch)
    align.recent (fun p => absent rfl p (next.privateOnly p))
  refine ⟨SystemSplit.seen legal.system.operations, metadata full.finish.rows, ?_, ?_⟩
  · rw [test]; rfl
  · rw [test]; rfl

theorem registered (ready : PublicDriver.Ready f x s) (legal : Legal f x s a out)
    (ok : PinCall a.flush.batch.stored.more r a.stack.pin) : RegistrationAt a x r := by
  cases r with
  | io | lookup =>
    cases eq : a.stack.pin with
    | none => exact eq
    | some => rw [eq] at ok; cases ok
  | register p =>
    cases eq : a.stack.pin with
    | none => rw [eq] at ok; cases ok
    | some t =>
      rw [eq] at ok
      have issue := (ready.valid.writer _ (FlushCalls.writer legal.user)).issued
      have valid : PinLive.Ready x :=
        ⟨issue.2.2.2.2, ready.valid.tracked, ready.valid.base.bound, issue.2.2.1, legal.mode⟩
      exact ⟨t, eq, PinLive.law _ a.flush.prepared a.flush.batch p _ valid ok⟩

theorem law (driver : PublicDriver.Law) (drafts : DraftPages.Law)
    (writes : WriteDirectory.Law) : Law := by
  intro f x s a out ready tracked legal
  obtain ⟨r, observed⟩ := legal.execution
  have calls := seen observed
  have saved := ((drafts f).2 _ _ ready tracked).2 _ _ _ _ _ _ legal.user
  have step := dispatch saved legal calls
  have check := (driver f).2 _ _ ready
  refine ⟨r, ⟨calls, registered ready legal observed.registration,
    FlushCalls.cutoff ready legal.user calls.submit,
    SweepRecords.seen legal.system.scan, extraction writes ready legal
      (FlushCalls.full saved legal.system), rfl,
    memory calls, ((BarrierRun.law (io r)).2 _ observed.memory _ _ _).1,
    failed a x r, step,
    (check.1 _ _ _ step).2.1,
    fun c => check.2 _ _ _ c c (.snoc .nil step (.quiet trivial))⟩, ?_⟩
  intro other possible
  exact Option.some.inj ((identified possible).symm.trans calls.decoded)

end MVCC.DeferredLive
