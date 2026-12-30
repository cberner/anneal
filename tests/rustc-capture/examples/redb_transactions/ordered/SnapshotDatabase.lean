-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SnapshotPages

namespace MVCC.SnapshotDatabase
open Reclaim Isolation PublicMap SnapshotPages
open GuardOps (State)
open SnapshotSchedule (file)

-- A pre-populated store checks acquisition independently of any
-- particular update path. The one-page and two-page fixtures share
-- the same journal and initial tracker construction.
def snapshot (xs : Rows) : Snapshot Rows := ⟨0, directory, xs⟩
def db (xs : Rows) : Database Rows :=
  { initialDB xs with header := ⟨fun _ => ⟨snapshot xs, none⟩, false, false⟩ }

def disk (s : Store) : Disk :=
  ⟨⟨s, []⟩, fun p => (s p).map fun _ => ⟨.data, 0, none, false⟩⟩
def sample (s : Store) (xs : Rows) : State :=
  ⟨db xs, Tracker.empty, Work.start (disk s) 0, snapshot xs, false, none, false⟩
def service := PhysicalDriver.initial BitmapPool.Client.full []

variable {s : Store} {xs : Rows}

theorem allocated (size : Pages.Physical file.size s) : Inventory file.size 0 (disk s) := by
  refine ⟨⟨size, .nil, fun _ mem => by cases mem⟩, ?_⟩
  intro p a record
  change (s p).map (fun _ => Allocation.mk .data 0 none false) = some a at record
  cases eq : s p with
  | none => rw [eq] at record; cases record
  | some bs =>
    rw [eq] at record
    cases Option.some.inj record
    exact ⟨⟨bs, eq⟩, Nat.le_refl _, (fun e => by cases e), fun _ e => by cases e⟩

theorem inactive {v} (witness : (sample s xs).holds v) : False := by
  cases witness with
  | inl guard => obtain ⟨_, _, eq, _⟩ := guard; cases eq
  | inr saved => cases saved

theorem ready (size : Pages.Physical file.size s)
    (backed : (api file).represents s directory xs)
    (covered : Covered (api file).config.links s (seed directory))
    (dir : OrderedTrees.Directory file s directory) :
    PublicDriver.Ready file (sample s xs) service := by
  have inv := allocated size
  have pinned : Registered (api file) (sample s xs) (snapshot xs) := by
    refine ⟨⟨backed, ?_⟩, Nat.le_refl _, fun h => False.elim (Nat.lt_irrefl _ h)⟩
    intro p path
    obtain ⟨bs, atP⟩ := covered p path
    refine ⟨⟨.data, 0, none, false⟩, ?_, rfl, Nat.le_refl _, fun _ e => by cases e⟩
    exact congrArg (Option.map (fun _ => Allocation.mk .data 0 none false)) atP
  have ok : Valid (api file) (sample s xs) :=
    ⟨Sound.start inv 0, Readers.empty_valid, Saves.empty_ordered,
      ⟨List.nodup_nil, fun _ mem => by cases mem⟩, pinned, pinned,
      (fun _ h => False.elim (inactive h)), (fun _ h => False.elim (vacant h)),
      (fun _ _ h => False.elim (vacant h)), fun _ h => by cases h⟩
  have empty : BitmapPool.Lists BitmapPool.Client.full [] :=
    fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩
  exact ⟨ok, (fun _ =>
    ⟨⟨⟨rfl, Buddy.reflexive _ _, empty, ⟨_, Shards.initial 0⟩, PageTracking.ignored _⟩,
      Unpersisted.reset inv⟩, (fun _ h => by cases h), fun _ => rfl⟩),
    ⟨dir, (fun _ h => False.elim (inactive h)), fun _ h => by cases h⟩⟩

def rows := snapshot data
noncomputable def world := sample pages data

theorem initial : PublicDriver.Ready file world service := by
  apply ready physical _ (fun _ => SnapshotPages.live) ⟨_, _, stored⟩
  rw [Api.represents, resolved]
  exact ⟨_, _, held, rfl⟩

end MVCC.SnapshotDatabase
