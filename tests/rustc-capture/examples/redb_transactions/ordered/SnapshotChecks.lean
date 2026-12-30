-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SnapshotHandles

namespace MVCC.SnapshotChecks
open Reclaim Isolation PublicMap SnapshotPages SnapshotDatabase SnapshotHandles
open SnapshotSchedule (file)
open PublicDriver (Invoke Run)
open RangeLog (blank put)
open PublicSnapshot (Acquisition Survives Consult)

def forward : Query := .scan .unbounded .unbounded false
def reverse : Query := .scan .unbounded .unbounded true
def ascending : Answer := .rows [([1], []), ([3], [42])]
def descending : Answer := .rows [([3], [42]), ([1], [])]

theorem calls (start : Acquisition file world service blank) :
    next.now = 1 ∧ cancel.now = 0 ∧
    Consult file world next delivered tbl tableOnly (.point [1]) (.point (some [])) ∧
    Consult file world next delivered tbl tableOnly (.point [2]) (.point none) ∧
    Consult file world next delivered tbl tableOnly forward ascending ∧
    Consult file world next delivered tbl tableOnly reverse descending ∧
    QueryCalls.Reply file cancel.store rows.root reverse descending ∧
    (¬QueryCalls.Reply file cancel.store rows.root forward descending) ∧
    (∀ p, p = 0 ∨ p = 1 →
      (Shards.remove delivered.alloc.privateSet p).1 = false) := by
  obtain ⟨_, _, _, _, _, _, every, compare⟩ := start.2.2
  have left := every _ _ _ _ _ _ (committed start)
  have right := every _ _ _ _ _ _ (aborted start)
  have same := compare _ _ _ _ _ _ _ _ _ _ _ _ (committed start) (aborted start)
  have found : (PublicIsolation.bindingAt file world).isSome = true := by
    rw [PublicIsolation.bindingAt]
    change ((api file).resolve pages directory).isSome = true
    rw [resolved]
    rfl
  have fwd : PublicAnswers.Request forward := ⟨trivial, trivial⟩
  have rev : PublicAnswers.Request reverse := ⟨trivial, trivial⟩
  have ascendingRun := (left.answers.2 _ fwd ascending).mpr ⟨found, rfl⟩
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (left.legal _ (by change 1 < 2 ^ 63; decide) _).mpr ⟨.inl rfl, found, rfl⟩
  · exact (left.legal _ (by change 1 < 2 ^ 63; decide) _).mpr ⟨.inl rfl, found, rfl⟩
  · exact (left.legal _ fwd _).mpr ⟨.inl rfl, found, rfl⟩
  · exact (left.legal _ rev _).mpr ⟨.inl rfl, found, rfl⟩
  · exact (right.answers.2 _ rev _).mpr ⟨found, rfl⟩
  · intro wrong
    have eq := same.unique _ _ _ ascendingRun wrong
    cases eq
  · intro p mem
    have lookup := left.held.safe.protectedPages.2 rfl
    have visited : Reach (api file).config.links pages (seed directory) p := by
      rcases mem with e | e <;> subst p
      · exact ⟨0, .root ⟨_, rfl, rfl⟩⟩
      · exact tableReached
    exact (lookup.1 p ((left.held.safe.frame.2.2.1 p).mpr visited)).1

def pick : Take := .row .unbounded .unbounded false [] true ([3], [42])
def key : Handle := ⟨3, .value⟩
def value : Handle := ⟨4, .value⟩
def pushed := position.push true ([3], [42])
def readOnce := put running 0 iter.name (some pushed)
def afterKey := put (put readOnce 0 iter.name none) 0 key.name none
def done := put afterKey 0 value.name none

noncomputable def pair := cancel.collect 0 alone pick.output
noncomputable def both := pair.readers
  (pair.db.readers.release 0 ⟨rows, [value, key, iter]⟩ iter)
noncomputable def lastOwner := both.readers
  (both.db.readers.release 0 ⟨rows, [value, key]⟩ key)
noncomputable def released := lastOwner.readers
  (lastOwner.db.readers.release 0 ⟨rows, [value]⟩ value)

noncomputable def picked : PublicIsolation.Steps :=
  backLog ++ [.client (.read (.owned 0 iter pick)), .client (.read (.drop 0 iter)),
    .client (.read (.drop 0 key))]

theorem yielded (start : Acquisition file world service blank)
    (prior : List Bool) (back : Bool) (item : Entry)
    (hit : answer (PublicMap.scan data .unbounded .unbounded false) prior back = some item) :
    QueryCalls.Yield file cancel.store rows.root
      (.row .unbounded .unbounded false prior back item) := by
  obtain ⟨_, _, _, _, _, _, every, _⟩ := start.2.2
  have survivor := every _ _ _ _ _ _ (aborted start)
  have entry : PublicIsolation.bindingAt file world = some table := resolved
  have present : (PublicIsolation.bindingAt file world).isSome = true := by
    rw [entry]
    rfl
  obtain ⟨raw, observed, run⟩ :=
    (survivor.held.present present).calls.bounds .unbounded .unbounded
      trivial trivial false (prior ++ [back])
  have tree := survivor.held.safe.tree
  rw [entry] at tree
  refine ⟨table, _, _, raw, (survivor.answers.1 _).mpr entry.symm, tree,
    trivial, trivial, (run _).mpr rfl, ?_⟩
  rw [observed, consume_snoc, List.map_append, List.map_singleton, List.getLast?_concat]
  exact congrArg (fun value => some (some value)) hit

def firstStep : Driver.Input Rows := .client (.read (.owned 0 iter pick))

theorem takeFirst (start : Acquisition file world service blank) :
    Run file world.acquire service (backLog ++ [firstStep]) pair service blank readOnce := by
  have take : Invoke file cancel service firstStep pair service :=
    .read (.owned (g := alone) iter pick rfl (.head _) rfl (yielded start [] true _ rfl))
  have step : RangeLog.Tick running firstStep.event readOnce :=
    .row (p := position) true _ rfl rfl rfl rfl
  exact (aborted start).1.snoc take step

theorem duplicate {y t d} :
    ¬Run file world.acquire service ((backLog ++ [firstStep]) ++ [firstStep])
      y t blank d :=
  fun path => by
    unfold firstStep pick at path
    exact Run.progress path

-- After the iterator and key are gone, the value alone keeps the
-- original pages pinned. Only the final release removes the reader.
theorem ownership (start : Acquisition file world service blank) :
    Survives file world service picked lastOwner service value rows blank afterKey ∧
    GuardOps.references lastOwner 0 = some 1 ∧
    Run file world.acquire service (picked ++ [.client (.read (.drop 0 value))])
      released service blank done ∧ GuardOps.references released 0 = none := by
  have stop : Invoke file pair service (.client (.read (.drop 0 iter))) both service :=
    .read (.drop (g := ⟨rows, [value, key, iter]⟩) iter rfl (.tail _ (.tail _ (.head _))))
  have unkey : Invoke file both service (.client (.read (.drop 0 key))) lastOwner service :=
    .read (.drop (g := ⟨rows, [value, key]⟩) key rfl (.tail _ (.head _)))
  have finish : Invoke file lastOwner service (.client (.read (.drop 0 value))) released service :=
    .read (.drop (g := ⟨rows, [value]⟩) value rfl (.head _))
  have keep := ((takeFirst start).snoc stop .drop).snoc unkey .drop
  exact ⟨⟨keep, ⟨⟨rows, [value]⟩, rfl, .head _, rfl⟩⟩, rfl, keep.snoc finish .drop, rfl⟩

-- A failed directory load releases only the registration it just
-- took. Both the first-reader and duplicate-id paths have to unwind.
theorem failure (readers : OrderedTrees.Law) (start : Acquisition file world service blank) :
    GuardOps.execute world (.build false) = some (none, GuardOps.references world) ∧
    Invoke file world service (.client (.read (.failed (.tree true)))) world service ∧
    GuardOps.execute readTable (.build false) = some (none, GuardOps.references readTable) ∧
    Invoke file readTable service (.client (.read (.failed (.tree false))))
      readTable service ∧ GuardOps.references readTable 0 = some 1 := by
  obtain ⟨_, _, _, _, _, _, every, _⟩ := start.2.2
  have live := (every _ _ _ _ _ _ (attached start)).replayed.ready
  have initialFail := (ReaderEvents.law readers file world SnapshotDatabase.initial.valid).1 (.build false)
  have nextFail := (ReaderEvents.law readers file readTable live.valid).1 (.build false)
  exact ⟨initialFail.1, .read initialFail.2, nextFail.1, .read nextFail.2, rfl⟩

end MVCC.SnapshotChecks
