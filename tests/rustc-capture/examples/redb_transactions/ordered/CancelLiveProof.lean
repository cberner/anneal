-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CancelLiveClient
import CancelCallsProof
import CancelRunProof
import NativeDispatchProof
import PinProof

namespace MVCC.CancelLive
open Reclaim Isolation PublicMap
open GuardOps (State)

variable {f : File} {x : State} {s : ServiceOps.State} {a : Input}
  {r : Cancellation.Input} {t : MemoryOps.State}

theorem savepoints (ok : x.tracker.saves.Ordered) (a : Input) (r) :
    Released x (a.endAt x r) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [created, List.pairwise_reverse, List.pairwise_map]
    exact (ok.2.filter _).imp fun h => h.1
  · intro key
    simp [created, Saves.kept, and_assoc]
  · intro p
    change p ∈ (x.tracker.saves.settle false).live ↔ _
    rw [Saves.settle_mem]
    have keep (q : Savepoint Rows) :
        x.tracker.saves.kept false q = true ↔
          q.persistent = false ∨ q.name ∉ x.tracker.saves.created := by
      simp [Saves.kept]
    have same (q : Savepoint Rows) : x.tracker.saves.finish false q = q := by
      cases q
      simp [Saves.finish]
    simp only [same, keep]
    constructor
    · intro got
      obtain ⟨q, live, kept, rfl⟩ := got
      exact ⟨live, kept⟩
    · intro got
      exact ⟨p, got.1, got.2, rfl⟩

theorem returned (ready : PublicDriver.Ready f x s) (legal : Legal f x s a r t) :
    a.order.Perm a.work.ledger.members ∧
    RollbackOps.Space r (undo a.work a.order).disk a.alloc a.order t ∧
    Returned x (a.endAt x r) a r := by
  have link := ready.service (ready.valid.writer _ legal.live).issued.2.2.2.2
  obtain ⟨actions, aligned⟩ := legal.before.actions ready.valid.sound link.aligned.memory
  have sound := (actions.effect ready.valid.sound).1
  obtain ⟨order, _, _, space, skip, drained⟩ :=
    (RollbackOps.law _ _ _ _ _ sound aligned).2 _ _ _ legal.unwind
  have endAt := (Cancellation.law _ x.db a.writer r).2.1
  refine ⟨order, space, endAt.2.1, endAt.2.2.1, rfl, rfl, rfl, ?_, skip, ?_⟩
  · cases r with
    | mk why io resize =>
      cases io with
      | true => exact .nil
      | false => exact order
  · intro p mem
    change p ∈ (if r.io then [] else a.order) at mem
    cases eq : r.io with
    | true => rw [eq] at mem; cases mem
    | false => rw [eq] at mem; exact drained eq p mem

theorem invoke (legal : Legal f x s a r t) :
    PublicDriver.Invoke f x s (a.event r) (a.endAt x r) { s with alloc := t } :=
  .cancel (.stop r legal.live legal.before legal.unwind)

theorem submitted {w y out} :
    NativeDispatch.Cancel (api f) x s w r y out ↔ Submitted f x s w r y out := by
  constructor
  · intro call
    cases call with
    | @stop w j alloc order t r live ops unwind =>
      obtain ⟨calls, ok⟩ := CancelCalls.available x.db.leak x.db.repair order r
      exact ⟨⟨w, j, alloc, order, calls⟩, t, ⟨live, ops, unwind, ok⟩, rfl, rfl, rfl⟩
  · intro call
    obtain ⟨a, t, legal, rfl, rfl, rfl⟩ := call
    exact .stop r legal.live legal.before legal.unwind

theorem law (driver : PublicDriver.Law) : Law := by
  refine ⟨?_, fun _ _ _ _ _ _ _ => submitted⟩
  intro f x s a r t ready legal
  have step := invoke legal
  have check := (driver f).2 _ _ ready
  obtain ⟨perm, space, result⟩ := returned ready legal
  exact ⟨CancelCalls.seen legal.records, (CancelRun.bound _ _ _ _ _).mp legal.records,
    perm, space, savepoints ready.valid.saves a r, result, step, (check.1 _ _ _ step).2.1,
    fun c => check.2 _ _ _ c c (.snoc .nil step (.quiet trivial))⟩

end MVCC.CancelLive
