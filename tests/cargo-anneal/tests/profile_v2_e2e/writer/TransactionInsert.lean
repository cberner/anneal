-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionGrant
import FirstInsertStart

namespace TransactionInsert
open MVCC MVCC.PublicMap MVCC.TableBytes MVCC.FirstWrite
open GrantFrames.Client (begin)
open FirstInsert

-- Exercise the pinned public insertion with two variable columns.
-- Its 21-byte leaf and the 89-byte directory in the next example
-- use different allocation orders.
noncomputable def row : Seed :=
  ⟨WriterPage.page, spare, [145, 2, 222], [18, 35, 52, 69, 86, 103], _, test false, 3600⟩

theorem pages : TreeFlow.RemovePath.Inputs file.format blank.directory (fun _ => none) :=
  ⟨Direct.Example.Pages.supported false, (fun _ _ _ _ h => by cases h),
    fun _ _ h => by cases h⟩

theorem checked (ran : FirstInsert.check false = true) : Checked row file := by
  refine ⟨.ordinary, rfl, rfl, rfl, pages, ?_, ?_, ?_⟩
  · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), by decide, by decide⟩
  · exact ⟨(fun _ _ h => by cases h), ⟨⟨by decide, by decide, by decide⟩,
      by decide, rfl, by decide, by decide⟩⟩
  · rw [Update.Plan.Trial.adding, Update.Plan.Trial.check, Bool.and_eq_true]
    exact ⟨rfl, ran⟩

-- A plausible fresh page in the same region, with identical bytes,
-- still does not match the destination of the actual request.
noncomputable def wrong : FiniteTable.Input :=
  { row.input file with delivered := [⟨⟨0, 2, 0⟩, some (row.image file)⟩] }

example : ¬FiniteTable.Accepted file begin.disk.arena.store none wrong := by
  intro bad
  have hit : wrong.trial.adding false file.format Direct.Calls.insertBytes
      blank.header (encode row.key) (encode row.value) (row.plan file) = true := bad.check.1
  rw [Update.Plan.Trial.adding, Update.Plan.Trial.check, Bool.and_eq_true] at hit
  have impossible : false = true := hit.1
  cases impossible

theorem rowGrant {h : Reclaim.Work} {x : MemoryOps.State} {now id}
    (ok : Checked row file) (sound : Reclaim.Sound (api file).config now id h)
    (aligned : MemoryOps.Aligned (api file).config h x)
    (active : x.user ≠ .closed)
    (ready : GrantFrames.Ready h.disk.arena.store x.bitmap false false 1 (allocated 1) []) :
    FirstGrant.Paid file row h x (job 21) (allocated 1) [] := by
  refine results.firstGrant _ _ _ _ _ _ _ ⟨ok, rfl,
    rfl, ⟨false, rfl⟩, rfl, ?_, ⟨_, _, sound⟩, aligned, active, ?_⟩
  · change PageWord.Located ⟨64, 320, 64⟩ 21 0 1
    exact ⟨by decide, by unfold Spec.Page.valid; decide,
      by unfold Buddy.Fits; decide, by decide⟩
  · exact ready

end TransactionInsert
