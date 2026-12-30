-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionPool
import RedbKernel

namespace TransactionCreate
open MVCC MVCC.Isolation MVCC.PublicMap MVCC.TableBytes MVCC.LiveDriver
open TransactionInsert (file results)
open TransactionDirectory (directory page)

theorem checked (ran : TransactionDirectory.check = true) :
    FirstWrite.Checked directory file := by
  refine ⟨.ordinary, rfl, rfl, rfl, TransactionInsert.pages, ?_, ?_, ?_⟩
  · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), by decide, by decide⟩
  · have room : directory.reserve.length = 128 := List.length_replicate
    refine ⟨(fun _ _ h => by cases h), ⟨⟨by decide, by decide, by decide⟩,
      by decide, room, ?_, ?_⟩⟩
    · rw [room]; decide
    · rw [room]; change 89 ≤ 128; decide
  · rw [Update.Plan.Trial.adding, Update.Plan.Trial.check, Bool.and_eq_true]
    exact ⟨rfl, ran⟩

-- Begin with two free extents in one region, an empty directory
-- and the first reader. The allocator chooses the larger extent.
def base : GuardOps.State := World.empty [] TransactionPool.pool
def initial := PhysicalDriver.initial TransactionPool.bits TransactionPool.pool
def opened := base.acquire
def active := opened.start
def service := PhysicalDriver.newWriter initial
def writer := Writers.start opened.db
def root : Root := some (header page 999 1)
def number := TableBytes.number page
noncomputable def data := active.work.issue (api file).config number
  (decode (directory.image file)) [TransactionPool.one]
def alloc := service.alloc.issued number (TransactionInsert.grew 1) [TransactionPool.one]
  (.track [number])
def privateService := { service with alloc }
noncomputable def op : Change Rows := change (.bulk []) root [] none data none
noncomputable def changed := active.edit writer op data
noncomputable def draft := Writers.advance writer op
def beginWrite : Item := ⟨opened, initial, .service .start, active, service⟩
noncomputable def create : Item :=
  ⟨active, service, .service (.change op), changed, privateService⟩

theorem start : Start file TransactionPool.pool TransactionPool.bits := TransactionPool.start

theorem first : LiveSnapshot.CanRead file base initial RangeLog.blank :=
  results.liveSnapshot.1 _ _ _ _ ((results.liveDriver file).1 _ _ start) (fun _ => rfl)

theorem ready : Ready file opened initial := by
  obtain ⟨stack, run⟩ := first.1
  exact (first.2 stack run).ready

theorem beginCall : Invoke file opened initial active service (.service .start) :=
  ⟨trivial, .start ⟨rfl, rfl, by unfold fits; decide, rfl⟩⟩

theorem created (ok : FirstWrite.Checked directory file) :
    Run file opened initial [beginWrite, create] changed privateService
      RangeLog.blank RangeLog.blank := by
  have current :=
    (((results.liveDriver file).2 _ _ ready).1 _ _ _ beginCall).after.publicState
  have grant : FirstGrant.Paid file directory active.work service.alloc
      (TransactionInsert.job 89) (TransactionInsert.grew 1) [TransactionPool.one] := by
    refine results.firstGrant _ _ _ _ _ _ _ ⟨ok, ?_, rfl, ⟨false, rfl⟩, rfl,
      ⟨by decide, by unfold Spec.Page.valid; decide, by unfold Buddy.Fits; decide,
        by decide⟩, ⟨_, _, current.valid.sound⟩, (current.service rfl).aligned.memory,
      (fun h => by cases h), TransactionPool.readyDirectory _⟩
    redb_kernel_refl
  have paid : FirstWrite.Delivered directory file active.work service.alloc data alloc :=
    grant.delivered
  have edit := FirstWrite.Client.create (u := active) (s := service) (w := writer)
    results.firstWrite ok rfl rfl current.valid.sound
    (current.service rfl).aligned.memory paid rfl rfl
  have call : Invoke file active service changed privateService (.service (.change op)) :=
    ⟨trivial, .change (w := writer) rfl edit⟩
  exact .snoc (.snoc .nil beginCall (.quiet trivial)) call (.quiet trivial)

end TransactionCreate
