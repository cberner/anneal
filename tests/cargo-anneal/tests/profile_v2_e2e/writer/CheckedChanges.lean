-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CheckedCalls
import SplitEditCheck
import MergeEditCheck
import LastInput
import PlanMiddle
import ReplacePlan
import LastClient

namespace CheckedCalls
open Trusted.MirSemantics Trusted.Framework Spec Dispatch TreeFlow Update Update.Machine
open Direct.Example (Cache backend)
open Hit (c base)
open WriterPage (page)

-- An absent deletion leaves the supplied page available. There is
-- no allocation request, including at the right edge of the leaf.
example : Covers true c compareWords TableExample.start Miss.key none
    Miss.schedule Miss.test (Hit.history Hit.held) Hit.supply 3600 := by
  obtain ⟨gone, out, n, invoked, _, seen, _⟩ := Miss.fromService
  refine covered ⟨Miss.schedule, none⟩ (EmptyEdit.tables.1 base)
    (Direct.Example.Pages.validBackend true) TableExample.ready
    ⟨fun _ => rfl, fun found => False.elim (found gone)⟩
    (fun _ h => Or.inl ⟨⟨rfl, Nat.le_refl 3⟩, h⟩)
    ⟨.ordinary, rfl, rfl, rfl, fun _ _ _ h => by cases h⟩ rfl ?_
    ⟨n, out, invoked, seen.2.2.2⟩
  change Miss.trial.cutting true c Hit.body Hit.before Miss.key _ = true
  rw [Plan.Trial.cutting, Plan.Trial.check, Bool.and_eq_true]
  exact ⟨rfl, Miss.checked⟩

-- In-place replacement writes a single private page. The old bytes
-- belong to the returned guard, so there is no pending page loan.
private theorem fits : Table.Space true c compareWords Hit.pick backend
    TableExample.start Hit.supply Hit.key (some Replace.value) := by
  have run := Replace.submit (fun _ => True) trivial
  refine ⟨run.2.1.1, ?_⟩
  intro b read
  have img : Hit.image = b := Option.some.inj read
  cases img
  intro xs stored pos seek
  have rows : Hit.rows = xs := Option.some.inj stored
  cases rows
  have found : (1, true) = pos := Option.some.inj seek
  cases found
  intro old readOld
  have pair : Hit.row 1 9 = old := Option.some.inj readOld
  cases pair
  exact run.2.2

example : Covers true c compareWords TableExample.start Hit.key (some Replace.value)
    Replace.plan.q Replace.test Replace.history Hit.supply 6040 := by
  refine covered Replace.plan (EmptyEdit.tables.1 base)
    (Direct.Example.Pages.validBackend true) TableExample.ready fits
    (fun _ h => Replace.submit _ h) Replace.valid rfl ?_
    ⟨6040, _, Replace.exercise.1, Replace.exercisePlan.2.2.1.2.2.2⟩
  change Replace.trial.adding true c Direct.Calls.insertWord Hit.before
    Hit.key Replace.value _ = true
  rw [Plan.Trial.adding, Plan.Trial.check, Bool.and_eq_true]
  exact ⟨Replace.issued, Replace.checkedPlan⟩

-- On final removal the private version retires the only page. The
-- old bytes remain accessible from the shared snapshot.
example : Covers true c compareWords Last.initial (FirstInsert.key true) none
    Last.schedule Last.test Last.history Hit.supply 3600 := by
  obtain ⟨_, _, ⟨n, run⟩, _, _, _, _, _, due, _⟩ := Last.verified
  refine covered ⟨Last.schedule, some .empty⟩ (EmptyEdit.tables.1 base)
    (Direct.Example.Pages.validBackend true) Last.ready Last.room
    (fun _ h => Or.inr (Last.submit _ ⟨⟨_, some .empty⟩, rfl, h⟩))
    ⟨.ordinary, rfl, rfl, rfl, Last.prepared.physical⟩ rfl ?_
    ⟨n+0, _, run 0, due⟩
  unfold passes
  rw [Plan.Trial.cutting, Plan.Trial.check, Bool.and_eq_true]
  exact ⟨Last.prepared.checked, Last.checked⟩

end CheckedCalls

namespace SplitEdit
open Trusted.MirSemantics Spec Update Update.Machine CheckedCalls
open Direct.Example (backend)
open Hit (c)

-- The feed must select both new leaf buffers and the root grant.
-- The original 64-byte leaf can no longer hold the four entries.
example :
    Covers true c compareWords start key (some value) plan.q test history feed budget := by
  obtain ⟨out, n, run, _, _, _, _, seen, _⟩ := exercisePlan
  refine covered plan (EmptyEdit.tables.1 Hit.base)
    (Direct.Example.Pages.validBackend true) current room
    (fun _ h => submit _ h) ⟨?_, rfl, rfl, rfl, valid⟩ rfl ?_
    ⟨n+0, out, run 0, seen.2.2.2⟩
  · change Plan.Installed 7 (SlotScan.run 7)
    rw [SlotScan.engine]
    exact .ordinary
  · change trial.adding true c Direct.Calls.insertWord Hit.before key value plan = true
    rw [Plan.Trial.adding, Plan.Trial.check, Bool.and_eq_true]
    exact ⟨issued, checkedPlan⟩

end SplitEdit

namespace MergeEdit
open Trusted.MirSemantics Spec Update Update.Machine CheckedCalls
open Direct.Example (backend)
open Hit (c)
open SplitEdit (key)

-- The next operation consumes the split tree. The checker decodes
-- the merged child and the new root on this same invocation.
example :
    Covers true c compareWords start key none plan.q test history supply budget := by
  obtain ⟨out, n, run, _, _, _, _, seen, _⟩ := exercisePlan
  refine covered plan (EmptyEdit.tables.1 Hit.base)
    (Direct.Example.Pages.validBackend true) current room
    (fun _ h => Or.inr (submit _ ⟨plan, selected, h⟩))
    ⟨?_, rfl, rfl, rfl, valid⟩ rfl ?_
    ⟨n+0, out, run 0, seen.2.2.2⟩
  · change Plan.Installed 11 (SlotScan.run 11)
    rw [SlotScan.engine]
    exact .ordinary
  · change trial.cutting true c Direct.Calls.deleteWord before key plan = true
    rw [Plan.Trial.cutting, Plan.Trial.check, Bool.and_eq_true]
    exact ⟨issued, checkedPlan⟩

end MergeEdit
