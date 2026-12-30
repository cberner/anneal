-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageScopeClient
import TreeStorageProof
import WorldProof

namespace MVCC.PageScope
open Spec TableBytes TreeStorage

variable {c : Config} {s : MVCC.Store} {r : Root} {h : Nat}
  {tree : Option View} {x : View} {p q : Page}

theorem inject (eq : key p = key q) : p = q := by
  cases p
  cases q
  simp only [key, Prod.mk.injEq] at eq
  rw [eq.1, eq.2.1, eq.2.2]

theorem list (x : View) : pages (some x) = x.pages := by
  simp only [pages, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem read (mem : p ∈ pages tree) : cache s tree p = store s p := by
  exact ite_eq_left (List.mem_map.mpr ⟨_, mem, rfl⟩)

theorem member {bs : Bytes} (found : cache s tree p = some bs) : p ∈ pages tree := by
  unfold cache at found
  by_cases hit : key p ∈ (pages tree).map key
  · obtain ⟨q, mem, eq⟩ := List.mem_map.mp hit
    rw [← inject eq]
    exact mem
  · rw [ite_eq_right hit] at found
    cases found

-- Invert one concrete edge. A decoded branch can only jump to a
-- child of that very view. A leaf cannot supply any branch edge.
theorem child (valid : WellFormedTree c (store s) h x) (mem : p ∈ x.pages) :
    p.valid ∧ ∀ raw, s (number p) = some raw →
      ∀ n, branchTo c raw n → ∃ q, q ∈ x.pages ∧ number q = n := by
  have root := (rootFacts valid).1
  induction h generalizing x p with
  | zero =>
    rw [View.pages, valid.1] at mem
    rw [(List.mem_cons.mp mem).resolve_right List.not_mem_nil]
    refine ⟨root, ?_⟩
    intro raw found n edge
    obtain ⟨_, _, _, branch, _⟩ := edge
    have leaf := Decode.leaf valid.2
    rw [here found, branch] at leaf
    cases leaf
  | succ h ih =>
    obtain ⟨vs, ks, _, branch, _, _, below, _, kids⟩ := valid
    have lift : ∀ v, v ∈ vs → ∀ q, q ∈ v.pages → q ∈ x.pages :=
      fun v hit q belongs => .tail _ (by rw [below]; exact List.mem_flatMap.mpr ⟨v, hit, belongs⟩)
    cases mem with
    | head =>
      refine ⟨root, ?_⟩
      intro raw found n edge
      obtain ⟨ps, _, q, got, has, eq⟩ := edge
      have parse := Decode.branch branch (Decode.roots kids)
      rw [here found, got] at parse
      cases parse
      obtain ⟨v, hit, rfl⟩ := List.mem_map.mp has
      exact ⟨_, lift v hit _ (.head _), eq⟩
    | tail _ rest =>
      rw [below] at rest
      obtain ⟨v, hit, sub⟩ := List.mem_flatMap.mp rest
      have lower := ih (kids _ hit) sub (rootFacts (kids _ hit)).1
      refine ⟨lower.1, ?_⟩
      intro raw found n edge
      obtain ⟨q, has, eq⟩ := lower.2 raw found n edge
      exact ⟨q, lift v hit q has, eq⟩

theorem within (held : Holds c s r h (some x)) {n : Nat} :
    Reach (children c) s (seed r) n ↔ ∃ p, p ∈ x.pages ∧ number p = n := by
  constructor
  · intro path
    obtain ⟨role, visit⟩ := path
    induction visit with
    | root entry =>
      obtain ⟨b, eq, id⟩ := entry
      subst r
      exact ⟨x.root, .head _, held.1.1.symm.trans id⟩
    | child _ image edge ih =>
      obtain ⟨p, mem, rfl⟩ := ih
      exact (child held.2.1 mem).2 _ image _ edge.2
  · intro hit
    obtain ⟨p, mem, rfl⟩ := hit
    exact (reached held p mem).1

theorem law : Law := by
  intro c s r h tree held
  cases tree with
  | none =>
    have root : r = none := by
      cases r with
      | none => rfl
      | some _ => cases held.1
    subst r
    refine ⟨(fun _ _ h => by cases h), held.2, (fun _ eq => by cases eq), ?_, ?_⟩
    · intro p
      exact ⟨fun hit => False.elim (hit rfl), fun mem => by cases mem⟩
    · intro n
      exact ⟨fun h => False.elim (Isolation.vacant h),
        fun h => by obtain ⟨_, mem, _⟩ := h; cases mem⟩
  | some x =>
    have same : ∀ p, p ∈ x.pages → cache s (some x) p = store s p :=
      fun _ mem => read (by rw [list]; exact mem)
    refine ⟨?_, (Tree.tree_laws _ _ _ _ held.2.1).2.2.2 _ same, ?_, ?_, ?_⟩
    · intro p bs hit
      have mem := member hit
      rw [list] at mem
      exact ⟨(child held.2.1 mem).1, (same _ mem).symm.trans hit⟩
    · intro y eq p mem
      cases eq
      exact (same _ mem).symm
    · intro p
      constructor
      · intro live
        cases got : cache s (some x) p with
        | none => exact False.elim (live got)
        | some _ => exact member got
      · intro mem
        rw [read mem]
        rw [list] at mem
        obtain ⟨raw, hit⟩ := (reached held p mem).2.1
        rw [store, hit]
        intro bad
        cases bad
    · intro n
      rw [list]
      exact within held

end MVCC.PageScope
