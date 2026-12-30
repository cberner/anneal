-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SnapshotExampleClient
import SnapshotClone
import SnapshotCleared
import ReleaseLiveProof

namespace MVCC.SnapshotExample
open Isolation PublicMap PublicSnapshot SnapshotDatabase SnapshotHandles
open SnapshotChecks
open SnapshotSchedule (file)
open RangeLog (blank)

open SnapshotSchedule in
theorem counted (driver : PublicDriver.Law) : Counted file := by
  have initial := (driver file).1 _ _ disk
  have acquire : PublicDriver.Invoke file empty PhysicalDriver.Client.vacant
      (.client (.read (.begin 0))) opened PhysicalDriver.Client.vacant :=
    .read (.start (.build true))
  have openedReady := ((driver file).2 _ _ initial).1 _ _ _ acquire
  have ready := (((driver file).2 _ _ openedReady.2.2).1 _ _ _ newWriter).2.2
  refine ⟨_, _, active, SnapshotSchedule.service, SnapshotSchedule.first,
    SnapshotSchedule.batch, owner, disk,
    .snoc .nil newWriter (.quiet trivial), rfl, rfl, ?_⟩
  intro r publishedOk
  obtain ⟨sweep, calls, code, decoded, op⟩ := submit r
  let out := match r with | .io => SnapshotSchedule.shut | _ => final
  let y := (request sweep calls).world active r
  let g : Registration Rows := ⟨old, [owner]⟩
  have result : PublicDriver.Ready file y out := (((driver file).2 _ _ ready).1 _ _ _ op).2.2
  have atI : y.db.readers.active 0 = some g := by
    cases r with
    | io => exact False.elim (publishedOk rfl)
    | lookup => rfl
    | register p => cases p <;> rfl
  have drop := (ReleaseLive.law driver file y out 0 g owner result atI (.head _)).1
  have finish : PublicDriver.Invoke file y out (.client (.read (.drop 0 owner)))
      (ReleaseLive.released y 0 g owner) out := .read (.drop owner atI (.head _))
  have done : (Readers.rest g owner).isEmpty = true := rfl
  simp only [ReleaseLive.Traces, done] at drop
  obtain ⟨_, _, _, ⟨u, log⟩, free⟩ := drop
  have frames := free _ log
  have bound := code.execution
  obtain ⟨other, run⟩ := bound
  have same : other = r := Option.some.inj ((DeferredCalls.identified run).symm.trans decoded)
  subst other
  have registered := DeferredLive.registered ready code run.registration
  refine ⟨request sweep calls, out, code, rfl, rfl, decoded, registered, ?_, ?_⟩
  · cases r with
    | io | lookup => exact registered
    | register p =>
      obtain ⟨t, recorded, pin⟩ := registered
      refine ⟨t, recorded, pin.checked.trans ?_⟩
      change PinRun.Fits 1 0 p ↔ p ≠ .add
      cases p with
      | lock => exact ⟨(fun _ fail => nomatch fail), fun _ => trivial⟩
      | add => exact ⟨(fun h => by cases h.1), fun ne => False.elim (ne rfl)⟩
      | done => exact ⟨(fun _ fail => nomatch fail),
          fun _ => show 1 < 18446744073709551615 from by decide⟩
  cases r with
  | io => exact False.elim (publishedOk rfl)
  | lookup => exact ⟨rfl, rfl, rfl, rfl, _, u, finish, rfl, rfl, log, frames⟩
  | register p =>
    cases p <;> exact ⟨rfl, rfl, rfl, rfl, _, u, finish, rfl, rfl, log, frames⟩

theorem law (driver : PublicDriver.Law) (tables : OrderedTrees.Law) : Law := by
  have ready := SnapshotDatabase.initial
  have start := acquire driver tables ready (c := blank) (fun _ => rfl)
  obtain ⟨one, _, hit, miss, up, down, _⟩ := calls start
  obtain ⟨keep, once, close, released⟩ := ownership start
  obtain ⟨first, failure, again, duplicate, live⟩ := failure tables start
  obtain ⟨written, error, _, _, _, _, pinned, _, absent, _⟩ :=
    SnapshotSchedule.results (PublicSnapshot.law driver tables)
  refine ⟨file, world, service, ready, start, rfl, rfl,
    ⟨_, _, _, _, _, committed start, one, rfl, hit, miss, up, down⟩,
    ⟨_, _, _, _, _, _, _, keep, rfl, rfl, once, close, released⟩, ?_,
    ⟨first, failure, _, _, _, _, _, attached start, again, duplicate, live⟩,
    ⟨_, _, _, _, _, _, SnapshotSchedule.disk, SnapshotSchedule.installed,
      written, error, pinned, absent⟩, counted driver, SnapshotCleared.checked driver tables⟩
  have held := SnapshotClone.shared start
  obtain ⟨_, _, _, _, _, _, every, _⟩ := start.2.2
  have path := (every _ _ _ _ _ _ held).walked SnapshotClone.copy.name SnapshotClone.second rfl rfl
  refine ⟨_, _, _, _, iter, _, SnapshotClone.second, held, ?_,
    by decide, rfl, rfl, rfl, rfl, rfl, path.1⟩
  exact ⟨⟨rows, ⟨9, .value⟩ :: ⟨8, .value⟩ :: SnapshotClone.extras.users⟩, rfl,
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), rfl⟩

end MVCC.SnapshotExample
