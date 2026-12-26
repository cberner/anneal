-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeCheckSpec
import Tree
import LeafEraseProofs
import PageBase

namespace TreeEdit.Example
open Spec Tree.Sample PageLog TreeFlow TreeFlow.RemovePath

-- Use the three encoded pages from Tree.Sample with lexicographic
-- byte keys. The root separates keys 2 and 5 with the non-row key 3.
noncomputable def config := byteKeys cfg

def directory : Directory := fun p =>
  match p.region, p.index, p.order with
  | 0, 0, 0 => some (.branch [page 1, page 2] [[3]])
  | 0, 1, 0 => some (.leaf left.rows)
  | 0, 2, 0 => some (.leaf right.rows)
  | _, _, _ => none

theorem entries {p : Page} {node : Node} (found : directory p = some node) :
    p = page 0 ∨ p = page 1 ∨ p = page 2 := by
  obtain ⟨r, i, n⟩ := p
  cases r with
  | succ => cases found
  | zero =>
    cases i with
    | zero =>
      cases n with
      | zero => exact .inl rfl
      | succ => cases found
    | succ i =>
      cases i with
      | zero =>
        cases n with
        | zero => exact .inr (.inl rfl)
        | succ => cases found
      | succ i =>
        cases i with
        | zero =>
          cases n with
          | zero => exact .inr (.inr rfl)
          | succ => cases found
        | succ => cases found

theorem leavesOk : leaf config data left.root left.rows ∧
    leaf config data right.root right.rows := by
  let ⟨_, a, b, _, rest⟩ := leaves.1
  let ⟨_, x, y, _, last⟩ := leaves.2
  exact ⟨⟨a, b, .cons (fun _ m => by cases m) .nil, rest⟩,
    ⟨x, y, .cons (fun _ m => by cases m) .nil, last⟩⟩

theorem stored : Present config data directory := by
  intro p node loc
  rcases entries loc with rfl | rfl | rfl
  · cases loc
    refine ⟨?_, _, goodBranch⟩
    intro q m
    cases m with
    | head => exact valid _ (by decide)
    | tail _ m => cases List.eq_of_mem_singleton m; exact valid _ (by decide)
  · cases loc; exact leavesOk.1
  · cases loc; exact leavesOk.2

theorem apart : Disjoint directory := by
  intro p q a b first second ne
  rcases entries first with rfl | rfl | rfl <;>
    rcases entries second with rfl | rfl | rfl
  · exact False.elim (ne rfl)
  · exact separated _ _ (by decide)
  · exact separated _ _ (by decide)
  · exact PageLog.other (separated _ _ (by decide))
  · exact False.elim (ne rfl)
  · exact separated _ _ (by decide)
  · exact PageLog.other (separated _ _ (by decide))
  · exact PageLog.other (separated _ _ (by decide))
  · exact False.elim (ne rfl)

theorem before : Starts config directory data 1 root := by
  have fits : PageInput.fits (some 1) := by
    intro n eq
    cases eq
    decide
  refine ⟨⟨⟨by decide, fun _ h => (by cases h), fits⟩, apart, stored⟩, ?_, ?_⟩
  · refine ⟨[left, right], [[3]], _, goodBranch, .next ?_ ?_ (.last right),
      rfl, rfl, (Tree.tree_laws _ _ _ _ good).2.2.1, ?_⟩
    · intro e m
      cases List.eq_of_mem_singleton m
      exact .inr rfl
    · intro e m
      change e ∈ right.rows at m
      cases List.eq_of_mem_singleton m
      rfl
    · intro v mem
      cases mem with
      | head => exact ⟨rfl, leavesOk.1⟩
      | tail _ m => cases List.eq_of_mem_singleton m; exact ⟨rfl, leavesOk.2⟩
  · intro p mem
    change p ∈ [page 0, page 1, page 2] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

def rootPage := rootData ++ zeros 3
def firstPage : Bytes := [1, 0, 1, 0, 9, 0, 0, 0, 2, 91] ++ zeros 54

noncomputable def branch : TreeFlow.Branch :=
  ⟨config, page 0, rootPage, [page 1, page 2], [[3]]⟩

theorem keys : BuilderBudget.Keys branch.ks := by
  intro k mem
  cases List.eq_of_mem_singleton mem
  decide

end TreeEdit.Example
