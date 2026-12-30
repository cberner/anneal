-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SnapshotHandles
import SnapshotExampleClient

namespace MVCC.SnapshotCleared
open Reclaim Isolation PublicMap TreeStorage TableBytes
open SnapshotSchedule (file)
open SnapshotPages (root raw shape Fits bytesOf directory)
open SnapshotDatabase (snapshot sample service)
open SnapshotHandles (tx tbl getLog)
open RangeLog (blank)
open PublicSnapshot (Acquisition Survives)

def contents : Rows := [(encode file.name, TableBytes.empty)]
noncomputable def pages : Store := fun p => if p = 0 then some (raw contents) else none
noncomputable def world := sample pages []

theorem room : Fits contents := by change 89 ≤ 4096; decide

theorem leaf : Spec.leaf file.format (store pages) root contents := by
  refine ⟨(fun h => by cases h), by change 1 < 65536; decide, .cons ?_ .nil,
    ?_, ?_, 0, bytesOf ⟨by decide, by decide, by decide⟩ rfl room rfl⟩
  · intro _ mem
    cases mem
  · change 12 + 1 < 4294967296
    decide
  · change 13 + 76 < 4294967296
    decide

theorem stored : Holds file.format pages directory 0 (some ⟨root, [], contents⟩) :=
  ⟨⟨rfl, by decide, rfl⟩, ⟨rfl, leaf⟩, by change 1 < 2 ^ 64; decide⟩

theorem resolved : (api file).resolve pages directory = some none := by
  have actual := ((DirectoryMap.law file.format file.extra file.name _ _).1 _ _ stored).2
  change DirectoryMap.resolve file.format file.name pages directory =
    (Spec.lookup (encode file.name) contents).bind read at actual
  rw [contents, Spec.lookup, ite_eq_left rfl] at actual
  exact actual.trans TableBytes.law.2.2.2.2.1

theorem visible {p} (hit : Live pages p) : p = 0 := by
  obtain ⟨_, bytes⟩ := hit
  cases Nat.decEq p 0 with
  | isTrue eq => exact eq
  | isFalse ne => rw [pages, ite_eq_right ne] at bytes; cases bytes

theorem physical : Pages.Physical file.size pages := by
  refine ⟨by decide, ?_, ?_⟩
  · intro p b hit
    cases visible ⟨b, hit⟩
    have atRoot : raw contents = b := Option.some.inj hit
    rw [← atRoot]
    exact ⟨rfl, ⟨by decide, by decide, by decide⟩, (shape room).symm⟩
  · intro p q a b ne
    exact False.elim (ne ((visible a).trans (visible b).symm))

theorem covered : Covered (api file).config.links pages (seed directory) := by
  intro p path
  obtain ⟨k, visit⟩ := path
  induction visit with
  | root entry =>
    obtain ⟨t, eq, atP⟩ := entry
    cases Option.some.inj eq
    cases atP
    exact ⟨_, rfl⟩
  | child _ hit edge ih =>
    cases visible ih
    have decoded := (here (p := root) hit).symm.trans (Decode.leaf leaf)
    rcases edge with ⟨_, _, _, _, branch, _⟩ | ⟨_, _, xs, row, b, found, mem, got, _⟩ | bad
    · rw [decoded] at branch
      cases branch
    · cases decoded.symm.trans found
      rw [List.eq_of_mem_singleton mem] at got
      have bad : none = some b := Option.some.inj (TableBytes.law.2.2.2.2.1.symm.trans got)
      cases bad
    · cases bad

theorem ready : PublicDriver.Ready file world service := by
  apply SnapshotDatabase.ready physical _ covered ⟨_, _, stored⟩
  rw [Api.represents, resolved]
  exact ⟨0, none, ⟨trivial, rfl⟩, rfl⟩

def rootOwner : Registration Rows := ⟨snapshot [], [tx]⟩
noncomputable def opened := world.acquire.readers
  (world.acquire.db.readers.attach 0 rootOwner .table)

theorem checked (driver : PublicDriver.Law) (tables : OrderedTrees.Law) :
    SnapshotExample.Cleared file := by
  have start : Acquisition file world service blank :=
    PublicSnapshot.acquire driver tables ready (fun _ => rfl)
  obtain ⟨_, _, _, _, _, _, every, both⟩ := start.2.2
  have readTx : Survives file world service [] world.acquire service tx (snapshot []) blank blank :=
    ⟨.nil, ⟨rootOwner, rfl, .head _, rfl⟩⟩
  have lookup := ((every _ _ _ _ _ _ readTx).answers.1 (some none)).mpr resolved.symm
  have op : PublicDriver.Invoke file world.acquire service (.client (.read (.attach 0 tx tbl)))
      opened service :=
    .read (.attach (g := rootOwner) tx .table rfl (.head _) trivial ⟨none, lookup⟩)
  have keep : Survives file world service getLog opened service tbl (snapshot []) blank blank :=
    ⟨.snoc .nil op (.quiet (by intro h; rcases h with eq | eq <;> cases eq)),
      ⟨⟨snapshot [], [tbl, tx]⟩, rfl, .head _, rfl⟩⟩
  have same := (both _ _ _ _ _ _ _ _ _ _ _ _ readTx keep).cleared resolved
  have call := (every _ _ _ _ _ _ keep).legal
  have present : (PublicIsolation.bindingAt file world).isSome = true :=
    congrArg Option.isSome resolved
  refine ⟨world, service, getLog, opened, tbl, ready, start, resolved, same.2.1, keep, rfl,
    ⟨none, lookup⟩, ?_, ?_⟩
  · exact (call _ (by change 1 < 2 ^ 63; decide) _).mpr ⟨.inl rfl, present, rfl⟩
  · intro reverse
    apply (call (.scan .unbounded .unbounded reverse) ⟨trivial, trivial⟩ _).mpr
    exact ⟨.inl rfl, present, by cases reverse <;> rfl⟩

end MVCC.SnapshotCleared
