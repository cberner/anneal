-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeExample
import TreeCount
import SpliceStored
import Lex

namespace TreeEdit.Flush.Variable
open Spec PageLog TreeFlow SpliceRun Tree.Sample Example

-- The encoded root in Tree.Sample has separator 3. Extend its left
-- child with a longer key below 3 and redirect the owned parent.
def entry : Entry := ([2, 1], [92])
def gap : Gap := ⟨[], left.rows, [entry], [], right.rows⟩
def place (i : Nat) : Rebuild.Grant := ⟨page (3 + i), zeros 64⟩
noncomputable def routes (k j : Bytes) : Bool :=
  match compareBytes k j with
  | .greater => false
  | _ => true
noncomputable def step : Frame :=
  ⟨⟨Example.branch, 0⟩, routes, true, place 1, place⟩
noncomputable def batch : Batch :=
  ⟨config, left.rows ++ [entry], byteSeparator none, place, fun _ => place, 1,
    some ⟨page 1, page 0, 0, 2, [step]⟩⟩

theorem shape :
    batch.plan = [left.rows ++ [entry]] ∧
    (step.routeAt batch.made).2 =
      some (⟨page 3, stale, some entry.1⟩, none) ∧
    batch.crown.nodes = [⟨page 0, stale, none⟩] ∧
    final directory batch.log (page 0) =
      some (.branch [page 3, page 2] [[3]]) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem encoder : Encoder config (byteSeparator none) := by
  intro a b first second
  refine ⟨fun _ h => (by cases h), ?_⟩
  unfold byteSeparator
  rw [ite_eq_right (by decide)]
  by_cases take : common a b + 1 < a.length ∧ common a b + 1 < b.length
  · rw [ite_eq_left take, List.length_take]
    exact Nat.le_trans (Nat.min_le_right _ _) second.2
  · rw [ite_eq_right take]
    exact first.2

theorem ready : batch.Inputs directory data := by
  refine ⟨before.1.1, Example.apart, Example.stored,
    List.cons_ne_nil _ _, by decide,
    ⟨by decide, ?_, ?_, fun _ _ _ eq => (by cases eq), ?_⟩,
    ?_, encoder, by decide, before.counted, ⟨left.rows, [entry], [], rfl, rfl⟩,
    ?_, ?_, ?_⟩
  · intro x m
    change x ∈ [([2], [91]), entry] at m
    cases m with
    | head => decide
    | tail _ m => cases List.eq_of_mem_singleton m; decide
  · refine .cons ?_ (.cons (fun _ m => nomatch m) .nil)
    intro x m
    cases List.eq_of_mem_singleton m
    rfl
  · intro v m w eq
    change v ∈ [[91], [92]] at m
    cases eq
    cases m with
    | head => rfl
    | tail _ m => cases List.eq_of_mem_singleton m; rfl
  · intro x m
    refine ⟨fun _ eq => (by cases eq), ?_⟩
    change x ∈ [([2], [91]), entry] at m
    cases m with
    | head => decide
    | tail _ m => cases List.eq_of_mem_singleton m; decide
  · intro p m
    cases List.eq_of_mem_singleton m
    exact ⟨left.rows, rfl⟩
  · intro a m
    cases List.eq_of_mem_singleton m
    exact ⟨rfl, before.1.1, Example.apart, Example.stored, rfl, rfl,
      (by decide : 0 < 2), Example.keys⟩
  · refine .cons ?_ (.cons (fun _ m => nomatch m) .nil)
    intro p m
    cases List.eq_of_mem_singleton m
    intro bad
    cases bad

theorem cursor : Cursor batch directory data gap := by
  refine ⟨List.cons_ne_nil _ _, rfl, rfl, (fun _ => rfl), ?_,
    root, left, before, rfl, rfl, rfl, rfl, ?_⟩
  · intro x m y n
    cases List.eq_of_mem_singleton m
    cases List.eq_of_mem_singleton n
    rfl
  · refine .child step [] left [right] .root rfl rfl rfl rfl rfl
      (.next ?_ ?_ (.last _)) ?_ ?_
    · intro x m
      cases List.eq_of_mem_singleton m
      exact .inr rfl
    · intro y m
      rw [Tree.contents_one] at m
      cases List.eq_of_mem_singleton m
      rfl
    · intro v m
      change v ∈ [left, right] at m
      cases m with
      | head => exact ⟨rfl, leavesOk.1⟩
      | tail _ m => cases List.eq_of_mem_singleton m; exact ⟨rfl, leavesOk.2⟩
    · intro k j
      change routes k j = true ↔ k = j ∨ compareBytes k j = .less
      rw [← (ByteKeys.total cfg).equal k j, routes]
      cases compareBytes k j with
      | less => exact ⟨fun _ => .inr rfl, fun _ => rfl⟩
      | equal => exact ⟨fun _ => .inl rfl, fun _ => rfl⟩
      | greater =>
        exact ⟨(fun m => nomatch m),
          fun h => h.elim (fun m => nomatch m) (fun m => nomatch m)⟩

theorem supply : batch.SupplyFits directory := by
  have fresh : Fresh directory (page 3) := by
    intro p n loc
    rcases entries loc with rfl | rfl | rfl <;>
      exact PageLog.other (separated _ _ (by decide))
  have room : BuilderBudget.Buffer config (page 3) (zeros 64) 17 :=
    ⟨valid _ (by decide), by decide, rfl, by decide, by decide⟩
  refine ⟨⟨⟨⟨fresh, room⟩, ?_⟩, trivial⟩, ⟨?_, trivial⟩, ?_⟩
  · intro _ large
    exact False.elim (Nat.not_lt_of_le (by decide : 17 ≤ 64) large)
  · exact fun copied => nomatch copied
  · exact fun bad => False.elim (Nat.lt_irrefl 1 bad)

def Redirected :=
  batch.Installed (page 0) ∧
    ∃ db, PageLog.execute config data batch.log = some db ∧
      db (page 2) = data (page 2) ∧
      Stored config (final directory batch.log) db 1 (page 0)
        [([2], [91]), entry, ([5], [87])]

theorem redirect (law : Preserve config (byteSeparator none)) : Redirected := by
  obtain ⟨_, _, _, _, _, x, eq, installed, _, _, db, run, _, _, keep, stored⟩ :=
    law batch directory data gap rfl rfl ready cursor supply
  rw [shape.2.2.1] at eq
  cases eq
  have off : page 2 ∉ [page 1, page 0] := by
    intro m
    rcases List.mem_cons.mp m with eq | last
    · cases eq
    · cases List.eq_of_mem_singleton last
  exact ⟨installed, db, run, (keep _ ⟨_, rfl⟩ off).1, stored⟩

-- The local log can count both entries as new. The cursor must
-- distinguish the retained prefix from the single addition.
theorem wrongCount :
    let b := { batch with add := 2 }
    b.Inputs directory data ∧ ¬ Cursor b directory data gap := by
  refine ⟨{ ready with added := ⟨[], batch.entries, [], rfl, rfl⟩ }, ?_⟩
  intro bad
  have eq : 2 = 1 := bad.2.1
  cases eq

-- An ordered buffer does not by itself exclude a duplicate in the
-- next leaf. Keep the same gap and try its first key as the run.
theorem crosses :
    let g := { gap with run := right.rows }
    ordered config g.buffer ∧
      ¬ Cursor { batch with entries := g.buffer } directory data g := by
  constructor
  · refine .cons ?_ (.cons (fun _ m => nomatch m) .nil)
    intro x m
    cases List.eq_of_mem_singleton m
    rfl
  · intro bad
    exact lt_irrefl (ByteKeys.total cfg) [5]
      (bad.2.2.2.2.1 ([5], [87]) (.head _) _ (.head _))

theorem wrongLeaf :
    let b := { batch with source := some ⟨page 2, page 0, 0, 2, [step]⟩ }
    ¬ Cursor b directory data gap := by
  intro b bad
  obtain ⟨t, v, init, _, _, leaf, rows, saved⟩ := bad.2.2.2.2.2
  have loc := (saved.focus init).1.image.2
  rw [leaf, rows] at loc
  change some (Node.leaf right.rows) = some (Node.leaf left.rows) at loc
  cases loc

end TreeEdit.Flush.Variable
