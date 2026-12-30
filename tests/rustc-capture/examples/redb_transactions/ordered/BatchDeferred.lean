-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BatchInventory

namespace MVCC.Materialize.Batch
open Reclaim Isolation PublicMap
open GuardOps (State)

def shut := NativePrepare.shut service.alloc service
def held := DirectDrain.hand shut 1 (.normal .deferred) []
def index : FlushPages.Index := ⟨none, none, []⟩
def pending := PhysicalDriver.newWriter held
def issued := numbered writer rs

theorem unretired (p : Nat) (a : Allocation)
    (entry : closing.disk.journal p = some a) : a.retired = none := by
  change (if pages.contains p then some ⟨.data, 0, none, false⟩ else none) =
    (some a : Option Allocation) at entry
  split at entry
  · cases Option.some.inj entry; rfl
  · cases entry

theorem retirements :
    QueueJournal.Source closing.now ((index.label batch).plan closing (.normal .deferred))
      disk ⟨pages, []⟩ [] := by
  have once := List.nodup_cons.mpr
    (show 400 ∉ List.range 400 ∧ (List.range 400).Nodup from
      ⟨fun h => Nat.lt_irrefl _ (List.mem_range.mp h), once⟩)
  constructor
  · change QueueIndex.unique (pages ++ []) = true
    rw [List.append_nil]
    exact uniqueOf _ once
  · intro p
    change pages.contains p = (pages ++ []).contains p
    rw [List.append_nil]
  · intro p hit
    refine ⟨⟨.data, 0, none, false⟩, ?_, rfl, Nat.le_refl _, fun _ h => by cases h⟩
    exact ite_eq_left (List.contains_iff_mem.mpr hit)
  · intro p empty
    cases empty
  · intro p
    exact ⟨(fun h => by cases h), fun h => False.elim (Nat.lt_irrefl _ h.1)⟩

theorem directory (x : State) (w : Draft Rows) (root : w.version.user.root = none) :
    FlushPages.Loaded schema x w none index := by
  refine ⟨⟨0, ?_⟩, ⟨0, trivial, rfl⟩, ?_⟩
  · rw [root]; exact ⟨trivial, rfl⟩
  · intro i p other
    have path := other.reach
    rw [root] at path
    exact False.elim (Isolation.vacant path)

theorem flush :
    ∃ log, FlushPages.Batch schema closing draft shut none .deferred index batch shut log := by
  have scanned : NativePrepare.Scanned closing .deferred shut none (index.label batch) :=
    ⟨⟨[], [], []⟩, [], [], ⟨[], []⟩, ⟨[], []⟩, ⟨[], [], shut.pending⟩,
      SnapshotSchedule.noRows _ unretired, rfl, rfl, rfl⟩
  obtain ⟨log, swept⟩ := SweepRecords.checked scanned
  refine ⟨log, directory _ _ rfl, ?_, swept, ⟨_, shut, .start [] rfl, rfl, .nil⟩,
    ⟨rfl, fun _ hit => False.elim (Isolation.vacant hit)⟩,
    .deferred ⟨[], []⟩ [] rfl retirements rfl rfl⟩
  apply List.all_eq_true.mpr
  intro p _
  rfl

def request (sweep : SweepRecords.Stack) (calls : DeferredCalls.Stack) : DeferredLive.Input :=
  ⟨⟨firstWriter, none, none, start.work, service.alloc, [], index, batch, shut, sweep⟩,
    false, calls⟩

theorem deferred : ∃ a, LiveDriver.Invoke schema start service published held
    (.deferred a (.register .done)) := by
  obtain ⟨sweep, checked⟩ := flush
  obtain ⟨calls, logged⟩ :=
    DeferredCalls.available ⟨[], []⟩ false false batch.stored (.register .done)
  let a := request sweep calls
  have close : WriteDirectory.Call schema start firstWriter service none none
      start.work service.alloc [] :=
    .close (r := none) (i := start.work) (set := []) 0 rfl
      (fun h => by cases h) (.skip (.inl rfl)) .nil rfl (.refl _)
  have result := (DeferredCalls.seen logged).decoded
  refine ⟨a, ⟨close, fun _ => ⟨rfl, rfl⟩, checked,
    ⟨.register .done, logged⟩, ?_⟩, result, rfl⟩
  rw [DeferredLive.Input.handoff, show a.stack = calls from rfl, result]
  exact ⟨(fun _ h => by cases h), .done⟩

end MVCC.Materialize.Batch
