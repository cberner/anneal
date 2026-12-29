-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueueJournalClient
import QueueStoreProof
import ServiceOpsProof

namespace MVCC.QueueJournal
open Reclaim Isolation QueueStore

variable {now : Nat} {u : Plan} {d : Disk} {t : Data} {system : List Nat}
  {M : Type} {x : World M} {b : Flush} {pass : Pass} {mem : Unpersisted.State}
  {s : ServiceOps.State}

theorem Source.recorded (src : Source now u d t system) (p : Nat) :
    u.released p = true ↔ p ∈ t.retired ∨ p ∈ system := by
  rw [src.record, List.contains_iff_mem, List.mem_append]

theorem Source.adminEntry (src : Source now u d t system)
    (ledger : LedgerOf u d) (p : Nat) (m : p ∈ system) :
    SystemRow u d p := by
  refine ⟨(src.recorded p).mpr (.inr m), ?_⟩
  cases src.admin p m with
  | inl old =>
    let ⟨a, entry, spans⟩ := old
    exact ⟨a, .inl entry, spans.1⟩
  | inr moved =>
    let ⟨a, hit⟩ := moved.2.2
    exact ⟨a, .inr hit, (ledger _ _ hit).2⟩

theorem separate (ledger : LedgerOf u d) {p a}
    (entry : d.journal p = some a) (data : a.family = .data)
    (sys : SystemRow u d p) : False := by
  let ⟨_, other, old, family⟩ := sys
  cases old with
  | inl found =>
    have same := Option.some.inj (entry.symm.trans found)
    subst other
    rw [data] at family
    cases family
  | inr moved =>
    rw [(ledger _ _ moved).1] at entry
    cases entry

theorem Source.accounted (src : Source now u d t system) (ledger : LedgerOf u d) :
    Accounted now u d t system := by
  refine ⟨?_, ?_, (List.nodup_append.mp (QueueIndex.noDuplicates _ src.unique)).2.1, ?_⟩
  · intro p e
    cases (src.recorded p).mp e with
    | inl user =>
      let ⟨a, entry, spans⟩ := src.user p user
      refine .inl ⟨a, entry, ?_⟩
      rw [spans.1]; exact spans
    | inr admin =>
      cases src.admin p admin with
      | inl old =>
        let ⟨a, entry, spans⟩ := old
        refine .inl ⟨a, entry, ?_⟩
        rw [spans.1]; exact spans
      | inr moved => exact .inr moved
  · intro p
    rw [Data.vector, List.mem_append, or_comm, src.reset]
    constructor
    · intro belongs
      cases belongs with
      | inl user =>
        let ⟨a, entry, spans⟩ := src.user p user
        exact ⟨a, entry, spans.1, .inl ((src.recorded p).mpr (.inl user))⟩
      | inr restore =>
        let ⟨le, a, entry, data, newer⟩ := restore
        exact ⟨a, entry, data, .inr ⟨le, newer⟩⟩
    · rintro ⟨a, entry, data, cause⟩
      cases cause with
      | inl e =>
        exact .inl (((src.recorded p).mp e).resolve_right fun m =>
          separate ledger entry data (src.adminEntry ledger p m))
      | inr requeue =>
        exact .inr ⟨requeue.1, a, entry, data, requeue.2⟩
  · intro p
    refine ⟨src.adminEntry ledger p, ?_⟩
    intro row
    refine ((src.recorded p).mp row.1).resolve_left ?_
    intro m
    let ⟨a, entry, spans⟩ := src.user p m
    exact separate ledger entry spans.1 row

theorem nonempty {xs : List Nat} {f : Nat → Prop} (eq : ∀ p, p ∈ xs ↔ f p) :
    (!xs.isEmpty) = true ↔ ∃ p, f p := by
  cases xs with
  | nil =>
    refine ⟨(fun h => by cases h), ?_⟩
    rintro ⟨p, h⟩
    cases (eq p).mpr h
  | cons p ps => exact ⟨fun _ => ⟨p, (eq p).mp (.head _)⟩, fun _ => rfl⟩

theorem predicate (align : Unpersisted.Matches x.window.durable b.finalWork.disk mem)
    (empty : ∀ p, b.finalWork.adopted p = none) :
    mem.pages = DeferredQueue.test x.window.durable (b.plan x (.normal .deferred))
      b.finalWork.disk := by
  funext p
  rw [align.live]
  simp only [DeferredQueue.test, Flush.plan, empty, Unpersisted.recent]
  cases b.finalWork.disk.journal p <;> rfl

theorem Sent.delivery (sent : Sent x b s pass)
    (ledger : LedgerOf (b.plan x pass) b.finalWork.disk)
    (empty : pass = .normal .deferred → ∀ p, b.finalWork.adopted p = none)
    (align : Unpersisted.Matches x.window.durable b.finalWork.disk s.pending) :
    Recorded b s.alloc ∧ Delivery x pass b := by
  cases sent with
  | durable r rows system log data done =>
    refine ⟨?_, ?_⟩
    · unfold Recorded; rw [← system]; exact log.record
    let ⟨retires, _, once, listed⟩ := log.accounted ledger
    let ⟨perm, path, quick⟩ := repaired done
    refine ⟨retires, fun _ => ⟨perm.nodup_iff.mpr once, ?_⟩,
      (fun h => by cases h), ?_⟩
    · exact fun p => perm.mem_iff.trans (listed p)
    · change b.queues.repair.path = (ReturnCode.policy b.quick x.db.repair).ds
      have eq : b.quick = r.requested := quick
      rw [eq, path]
  | deferred r rows system log done flag =>
    refine ⟨?_, ?_⟩
    · unfold Recorded; rw [← system]; exact log.record
    let ⟨retires, users, once, listed⟩ := log.accounted ledger
    let ⟨initial, added, perm, skip, saved, _⟩ := diverted done
    have eq : b.deferred.initial ++ b.deferred.added = r.input := by
      rw [initial, added]; rfl
    have check := predicate align (empty rfl)
    rw [check] at perm skip saved
    refine ⟨retires, (fun h => by cases h), ?_, ?_⟩
    · intro _
      refine ⟨?_, ?_, skip, perm⟩
      · rw [eq]; exact once
      · rw [eq]; exact listed
    · simp only [Hints, flag, flags, saved]
      exact ⟨True.intro, nonempty users⟩
  | after purge r rows data system log done flag =>
    refine ⟨?_, ?_⟩
    · have none : s.alloc.deferred = [] := congrArg Data.retired data
      unfold Recorded; rw [← system, none]; exact log.record
    let ⟨retires, _, _, listed⟩ := log.accounted ledger
    have perm : rows.flatten.Perm r.input := (written done).1
    refine ⟨retires, (fun h => by cases h), (fun h => by cases h), ?_⟩
    simp only [Hints, flag, flags]
    exact ⟨rfl, nonempty (fun p => perm.mem_iff.trans (listed p))⟩

theorem law : Law :=
  ⟨fun _ _ _ _ _ src => src.accounted, fun _ _ _ _ _ sent => sent.delivery⟩

end MVCC.QueueJournal
