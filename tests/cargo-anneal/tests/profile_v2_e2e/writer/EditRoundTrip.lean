-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplitEditCheck
import MergeEditCheck
import WordOrder
import RedbKernel
import CheckedReturn

namespace EditRoundTrip
open Trusted.MirSemantics Trusted.Framework Update Update.Machine Spec
open Direct.Example (Cache)
open Hit (c)

def Completed (a : Plan.Trial State Cache) (out : Out) :=
  (∃ n, ∀ k, Caller.invoke a.raw.e a.raw.f a.raw.q (n + k) = some out) ∧
  ∀ k v, Caller.invoke a.raw.e a.raw.f a.raw.q k = some v → v = out

-- These are separate public calls. Reopen the same three pages
-- and header in the fresh removal receiver. The post-merge root
-- is on a new page, so compare lookups, not physical addresses.
def Reopened (out : Out) :=
  Memory.root SplitEdit.engine.program 7 SplitEdit.input out.callerMem =
    Memory.root MergeEdit.engine.program 11 MergeEdit.input MergeEdit.input.callerMem ∧
  MergeEdit.trial.initial = SplitEdit.trial.held.read ∧
  ∀ i, i ∈ [2, 3, 4] →
    let addr := EmptyEdit.ptr (13 + i)
    Memory.buffer out.callerMem addr 64 =
      SplitEdit.trial.held.read (SplitEdit.target i) ∧
    Memory.buffer MergeEdit.input.callerMem addr 64 =
      Memory.buffer out.callerMem addr 64

def Restored :=
  ∃ first last, Completed SplitEdit.trial first ∧ Reopened first ∧
    Completed MergeEdit.trial last ∧
    Memory.buffer last.callerMem (EmptyEdit.ptr 18) 64 =
      MergeEdit.final.read MergeEdit.root.1 ∧
    SplitEdit.trial.Seen none (some SplitEdit.root) 4 none first ∧
    MergeEdit.trial.Seen (some SplitEdit.value) (some MergeEdit.root) 3 none last ∧
    ∃ h, ∀ k, readKey c MergeEdit.final.read compareWords (h + 1)
        (some MergeEdit.root.1) k =
      readKey c SplitEdit.store compareWords 1 (some WriterPage.page) k

private theorem prior (k : Bytes) :
    readKey c SplitEdit.store compareWords 1 (some WriterPage.page) k =
      some (lookup k SplitEdit.old) :=
  (MapProof.access_law _ _ (WordOrder.total { Hit.base with valueWidth := some 8 })
    _ _ _ SplitEdit.starts.2.1).1 k

theorem joined (split : SplitEdit.Split) (merge : MergeEdit.Merged) : Restored := by
  obtain ⟨first, n, began, unique, pages, _, _, a, _⟩ := split
  obtain ⟨last, m, finished, only, merged, _, _, b, _, _, _, h, read⟩ := merge
  change SplitEdit.savedOnReturn first.callerMem = 4 at pages
  change MergeEdit.savedOnReturn last.callerMem = 4 at merged
  unfold SplitEdit.savedOnReturn at pages
  unfold MergeEdit.savedOnReturn at merged
  split at pages
  · rename_i ready
    rw [Bool.and_eq_true, Bool.and_eq_true] at ready
    obtain ⟨⟨left, right⟩, root⟩ := ready
    have stored := of_decide_eq_true left
    have sibling := of_decide_eq_true right
    have parent := of_decide_eq_true root
    refine ⟨first, last, ⟨⟨n, began⟩, unique⟩, ⟨a.2.1.trans ?_, rfl, ?_⟩,
      ⟨⟨m, finished⟩, only⟩, ?_, a, b, h, fun k => (read k).trans (prior k).symm⟩
    · redb_kernel_refl
    · intro i mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact ⟨stored, Eq.trans (by redb_kernel_refl) stored.symm⟩
      · exact ⟨sibling, Eq.trans (by redb_kernel_refl) sibling.symm⟩
      · exact ⟨parent, Eq.trans (by redb_kernel_refl) parent.symm⟩
    · split at merged
      · rename_i live
        exact of_decide_eq_true live
      · cases merged
  · cases pages

theorem exercise : Restored := joined SplitEdit.exercisePlan MergeEdit.exercisePlan

end EditRoundTrip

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
