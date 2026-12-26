-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeEdits

namespace TreeEdit.Example
open Spec Tree.Sample PageLog TreeFlow TreeFlow.Cascade

noncomputable def layer : Lift.Layer :=
  ⟨branch, 0, [2], [93], true, 0, page 1, firstPage⟩
noncomputable def tip : Tip :=
  ⟨layer.childSource, layer.rightmost, false, true, ([2], [91]), [], []⟩
noncomputable def copied := Rebuild.result tip.x (page 3) none
noncomputable def changed := Lift.forward copied (page 0, stale) none
noncomputable def writes :=
  [tip.patch (page 3), tip.oldRetired, ⟨page 0, Lift.edit layer copied⟩]

theorem found : tip.Open directory data := by
  refine ⟨rfl, rfl, ⟨?_, ?_, by decide, by decide⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro n h
    cases h
  · intro n h
    cases h
    rfl
  · intro x h
    change x ∈ [([2], [91])] at h
    cases List.eq_of_mem_singleton h
    decide
  · intro e m
    cases m
  · intro e m
    cases m
  · intro h
    cases h

theorem granted : LeafCall.CopyStorage tip.a directory (page 3) (zeros 64) := by
  have safe : Fresh directory (page 3) := by
    intro p node loc
    rcases entries loc with rfl | rfl | rfl <;>
      exact PageLog.other (separated _ _ (by decide))
  have len : (zeros 64).length = 64 := List.length_replicate
  exact ⟨⟨safe, valid _ (by decide), by decide, len,
    by rw [len]; decide, Nat.le_of_eq len.symm⟩, len⟩

theorem leftSlot : Located config branch.ks [2] 0 false := by
  refine ⟨by decide, ⟨fun h => (by cases h), fun h => (by cases h)⟩, ?_, ?_⟩
  · intro i k _ neg
    exact False.elim (Nat.not_lt_zero i neg)
  · intro i k atKey _
    cases i with
    | zero => cases atKey; exact .inr rfl
    | succ => cases atKey

theorem replace : Put (byteSeparator none) directory data layer.parent true
    changed writes [page 0, page 1] := by
  have go : Put (byteSeparator none) directory data layer.childSource
      layer.rightmost copied [tip.patch (page 3), tip.oldRetired] [page 1] :=
    .tip tip found
      (.copy rfl (fun ok => by cases ok.1) rfl ⟨page 3, zeros 64⟩ granted)
      ⟨fun _ => rfl, fun _ _ someKey => by cases someKey⟩
  exact .step layer ⟨rfl, rfl, rfl, keys⟩ ⟨false, leftSlot⟩ go
    (fun m => by cases List.eq_of_mem_singleton m)
    (.inplace rfl (fun same => by cases same.1))

-- Replacing with an equal-length value copies the immutable leaf and
-- redirects an owned root. The right leaf retains all 64 bytes.
def Redirected : Prop :=
    ∃ db ys, PageLog.execute config data writes = some db ∧
      db (page 2) = data (page 2) ∧ ys.length = 2 ∧
      Edited [2] [93] changed root.rows ys ∧
      Stored config (final directory writes) db 1 (page 0) ys

theorem redirect (law : TreeCheck.Production) : Redirected := by
  let ⟨_, _, _, _, _, db, run, _, _, keeps, ys, edit, size, live⟩ :=
    (law.2.2.2 cfg).2.2.2.1 directory data 1 root _ _ _ _ _ _
      before rfl rfl replace (.keep rfl)
  have off : page 2 ∉ [page 0, page 1] := by
    intro mem
    cases mem with
    | tail _ h => cases List.eq_of_mem_singleton h
  rw [List.append_nil] at run live
  exact ⟨db, ys, run, (keeps (page 2) ⟨_, rfl⟩ off).1, size, edit, live⟩

-- Neither sending 2 right at 3 nor borrowing the whole right key
-- when both keys can be shortened implements this search contract.
theorem wrongSlot (hit : Bool) : ¬ Located config branch.ks [2] 1 hit := by
  intro h
  have bad := h.2.2.1 0 [3] rfl (by decide)
  cases bad

theorem wrongPrefix : ¬ Boundary (byteSeparator none)
    [([1, 2], [])] [([2, 3], [])] [2, 3] := by
  intro h
  have bad := h ([1, 2], []) ([2, 3], []) rfl rfl
  cases bad

end TreeEdit.Example
