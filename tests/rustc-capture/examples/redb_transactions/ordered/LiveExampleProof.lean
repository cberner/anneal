-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LiveExampleClient
import LiveSnapshotProof
import LiveTransfers
import SnapshotChecks

namespace MVCC.LiveExample
open Isolation PublicMap LiveDriver LiveSnapshot SnapshotDatabase SnapshotPages SnapshotHandles
open SnapshotChecks
open SnapshotSchedule (file)
open RangeLog (blank)

theorem query {q b} (call : PublicSnapshot.Consult file world next delivered tbl tableOnly q b) :
    Ask file world next delivered tbl tableOnly q b :=
  ⟨⟨trivial, call.1⟩, call.2⟩

theorem commit (driver : LiveDriver.Law) (opened : Ready file world.acquire service)
    (start : PublicSnapshot.Acquisition file world service blank) :
    Published file world service := by
  obtain ⟨run, a, call, _⟩ := prepared start
  obtain ⟨xs, past, _⟩ := LiveTransfers.records run rfl
  have path := past.snoc call (.quiet trivial)
  have replay := ((driver file).2 _ _ opened).2 _ _ _ _ _ path
  obtain ⟨one, _, hit, miss, forward, reverse, _⟩ := calls start
  exact ⟨_, _, _, _, tbl, ⟨⟨path, (committed start).2⟩, replay⟩,
    ⟨_, _, a, List.mem_append.mpr (.inr (.head _))⟩, one, rfl, rfl,
    query hit, query miss, query forward, query reverse⟩

theorem abort (driver : LiveDriver.Law) (opened : Ready file world.acquire service)
    (start : PublicSnapshot.Acquisition file world service blank) :
    Aborted file world service := by
  obtain ⟨keep, one, _, zero⟩ := ownership start
  obtain ⟨xs, path, eq⟩ := LiveTransfers.records keep.1 rfl
  have replay := ((driver file).2 _ _ opened).2 _ _ _ _ _ path
  have mem : Driver.Input.cancel first SnapshotSchedule.abort ∈ xs.map Item.op := by
    rw [eq]
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (.tail _ (.head _)))))
  let g := Registration.mk rows [value]
  obtain ⟨stack, uses⟩ := (ReleaseLive.release 0 0).1
  have call : Invoke file lastOwner service released service (.release 0 g value (some stack)) :=
    ⟨rfl, .head _, rfl, rfl, rfl, uses⟩
  have checked := ((driver file).2 _ _ replay.ready).1 _ _ _ call
  exact ⟨xs, _, _, _, _, ⟨⟨path, keep.2⟩, replay⟩, LiveTransfers.cancelled mem, rfl, rfl,
    one, g, stack, released, done, path.snoc call .drop, checked,
    checked.observed.2.2, zero⟩

theorem law (driver : LiveDriver.Law) (readers : ReaderLive.Law)
    (snapshots : LiveSnapshot.Law) : Law := by
  have init : Ready file world service := ⟨SnapshotDatabase.initial, fun _ act => by cases act⟩
  have vacant : RangeLog.Vacant blank world.db.readers.next := fun _ => rfl
  have read := snapshots.1 _ _ _ _ init vacant
  obtain ⟨stack, opened⟩ := read.1
  have seen := read.2 stack opened
  have start := seen.checked.success rfl blank vacant
  obtain ⟨failed, err⟩ := readers.1 world (.build false) (.inl rfl)
  have bad : Invoke file world service world service (.acquire failed (.build false)) :=
    ⟨err, rfl, rfl⟩
  have returned := ((driver file).2 _ _ init).1 _ _ _ bad
  have room : ReaderLive.count world + ReaderLive.persistent world < 18446744073709551615 :=
    show 0 < 18446744073709551615 from by decide
  exact ⟨file, world, service, init, rfl, rfl, rfl,
    ⟨failed, .snoc .nil bad (.quiet trivial), returned.observed.2.2.mpr room⟩,
    ⟨stack, seen.returns.mpr room⟩, read, commit driver seen.ready start,
    abort driver seen.ready start⟩

end MVCC.LiveExample
