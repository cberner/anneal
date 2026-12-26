-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeImage

namespace TreeEdit
open Spec PageLog TreeFlow

variable {c : Config} {d : Directory} {s : Store} {cmp : Compare}
  {t u : View} {h k : Nat} {p : Page} {xs : List View} {ks : List Bytes}

theorem memberRows {a : Entry} (mem : t ∈ xs) (row : a ∈ t.rows) :
    a ∈ contents xs := Tree.member.mpr ⟨t, mem, row⟩

theorem firstChild (part : Partition c xs ks) : ∃ t ts, xs = t :: ts := by
  cases part <;> exact ⟨_, _, rfl⟩

-- Two paths to one number must agree on its height and reach a common
-- row. Follow the first child on each side until a nonempty leaf.
theorem Image.common (a : Image c d h t) (b : Image c d k u)
    (data : Present c s d) (same : t.root = u.root) :
    h = k ∧ ∃ row, row ∈ t.rows ∧ row ∈ u.rows := by
  induction h generalizing t k u with
  | zero =>
    have loc : d t.root = some (.leaf t.rows) := a.2
    let ⟨height, rows⟩ := b.ofLeaf (same ▸ loc)
    refine ⟨height.symm, ?_⟩
    rw [rows]
    have live := (data _ _ loc).1
    cases eq : t.rows with
    | nil => exact False.elim (live eq)
    | cons x xs => exact ⟨x, .head _, .head _⟩
  | succ h ih =>
    let ⟨vs, ks, loc, part, rows, _, sub⟩ := a
    let ⟨l, ws, height, roots, rest, items, _, other⟩ :=
      b.ofBranch (show d u.root = _ from (congrArg d same.symm).trans loc)
    obtain ⟨v, vs', rfl⟩ := firstChild part
    obtain ⟨w, ws', rfl⟩ := firstChild rest
    have eq := (List.cons.inj roots).1
    let ⟨hl, x, here, there⟩ := ih (sub v (.head _)) (other w (.head _)) eq.symm
    rw [rows, items, height, hl]
    exact ⟨rfl, x, memberRows (.head _) here, memberRows (.head _) there⟩

theorem Image.nonempty (a : Image c d h t) (data : Present c s d) :
    t.rows ≠ [] := by
  let ⟨_, _, mem, _⟩ := a.common a data rfl
  intro eq
  rw [eq] at mem
  cases mem

-- Recover a subtree at an arbitrary reachable address. Its rows are
-- present in the original tree, even before proving page separation.
theorem Image.locate (a : Image c d h t) (m : p ∈ t.pages) :
    ∃ k u, k ≤ h ∧ Image c d k u ∧ u.root = p ∧
      ∀ x, x ∈ u.rows → x ∈ t.rows := by
  induction h generalizing t with
  | zero =>
    rw [View.pages, a.1] at m
    exact ⟨0, t, Nat.le_refl _, a, (List.eq_of_mem_singleton m).symm, fun _ x => x⟩
  | succ h ih =>
    cases m with
    | head => exact ⟨_, t, Nat.le_refl _, a, rfl, fun _ x => x⟩
    | tail _ m =>
      let ⟨vs, _, _, _, rows, below, sub⟩ := a
      rw [below] at m
      let ⟨v, mem, here⟩ := Tree.member.mp m
      let ⟨k, u, le, img, eq, incl⟩ := ih (sub v mem) here
      rw [rows]
      exact ⟨k, u, Nat.le_succ_of_le le, img, eq,
        fun x hx => memberRows mem (incl x hx)⟩

theorem Image.overlap (a : Image c d h t) (b : Image c d k u)
    (data : Present c s d) (here : p ∈ t.pages) (there : p ∈ u.pages) :
    ∃ x, x ∈ t.rows ∧ x ∈ u.rows := by
  let ⟨_, _, _, left, eq, l⟩ := a.locate here
  let ⟨_, _, _, right, same, r⟩ := b.locate there
  let ⟨_, x, hx, hy⟩ := left.common right data (eq.trans same.symm)
  exact ⟨x, l x hx, r x hy⟩

theorem lt_irrefl (order : KeyOrder c cmp) (x : Bytes) : ¬c.lt x x := by
  intro lt
  cases ((order.equal x x).mpr rfl).symm.trans ((order.less x x).mpr lt)

theorem across (order : KeyOrder c cmp) {a b k : Bytes}
    (l : a = k ∨ c.lt a k) (r : c.lt k b) : c.lt a b := by
  cases l with
  | inl eq => exact eq.symm ▸ r
  | inr lt => exact order.trans _ _ _ lt r

end TreeEdit
