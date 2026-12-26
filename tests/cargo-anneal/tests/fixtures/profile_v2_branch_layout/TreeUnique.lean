-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeReach

namespace TreeEdit
open Spec PageLog TreeFlow

variable {c : Config} {d : Directory} {s : Store} {cmp : Compare}
  {t u : View} {h : Nat} {p q : Page} {vs : List View} {ks : List Bytes}

theorem pairAppend {α : Type} {rel : α → α → Prop} {xs ys : List α}
    (left : xs.Pairwise rel) (right : ys.Pairwise rel)
    (across : ∀ x, x ∈ xs → ∀ y, y ∈ ys → rel x y) :
    (xs ++ ys).Pairwise rel := by
  induction left with
  | nil => exact right
  | @cons x xs here _ ih =>
    refine .cons ?_ (ih fun a ha => across a (.tail _ ha))
    intro y hy
    cases List.mem_append.mp hy with
    | inl h => exact here y h
    | inr h => exact across x (.head _) y h

theorem apart (alloc : Disjoint d) (a : Cascade.Held d p)
    (b : Cascade.Held d q) (ne : p ≠ q) : separate p q := by
  let ⟨_, x⟩ := a
  let ⟨_, y⟩ := b
  exact alloc _ _ _ _ x y ne

-- Inside one directory a repeated page would force a repeated key.
-- The partition excludes this even when the separator is a short key
-- that does not occur in the leaves.
theorem siblings (order : KeyOrder c cmp) (base : RemovePath.Inputs c d s)
    (part : Partition c vs ks) (sub : ∀ v, v ∈ vs → Image c d h v)
    (each : ∀ v, v ∈ vs → v.pages.Pairwise separate) :
    (vs.flatMap View.pages).Pairwise separate := by
  induction part with
  | last v =>
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact each v (.head _)
  | @next v vs k ks left right _ ih =>
    rw [List.flatMap_cons]
    have children := fun u (mem : u ∈ vs) => sub u (.tail v mem)
    refine pairAppend (each v (.head _))
      (ih children (fun u mem => each u (.tail v mem))) ?_
    intro p hp q hq
    let ⟨u, hu, m⟩ := Tree.member.mp hq
    have a := sub v (.head _)
    have b := children u hu
    apply apart base.2.1 (a.tracked _ hp) (b.tracked _ m)
    intro eq
    subst q
    let ⟨x, hx, hy⟩ := a.overlap b base.2.2 hp m
    exact lt_irrefl order _ (across order (left _ hx) (right _ (memberRows hu hy)))

theorem Image.noBack (a : Image c d (h + 1) t) (b : Image c d h u)
    (data : Present c s d) : t.root ∉ u.pages := by
  intro mem
  let ⟨n, _, le, img, same, _⟩ := b.locate mem
  have height := (img.common a data same).1
  exact Nat.not_lt_of_le le (Nat.lt_of_succ_le (Nat.le_of_eq height.symm))

theorem Image.tree (a : Image c d h t)
    (order : KeyOrder c cmp) (base : RemovePath.Inputs c d s) :
    WellFormedTree c s h t := by
  induction h generalizing t with
  | zero => exact ⟨a.1, base.2.2 _ _ a.2⟩
  | succ h ih =>
    let ⟨vs, ks, loc, part, rows, below, sub⟩ := a
    let ⟨_, used, node⟩ := base.2.2 _ _ loc
    have good := fun v mem => ih (sub v mem)
    refine ⟨vs, ks, used, node, part, rows, below, ?_, good⟩
    refine .cons ?_ ?_
    · intro q mem
      have target := a.tracked q (.tail _ mem)
      apply apart base.2.1 a.atRoot target
      intro eq
      subst q
      rw [below] at mem
      let ⟨v, here, found⟩ := Tree.member.mp mem
      exact a.noBack (sub v here) base.2.2 found
    · rw [below]
      exact siblings order base part sub fun v mem =>
        (Tree.tree_laws _ _ _ _ (good v mem)).2.2.1

theorem Image.stored (a : Image c d h t) (order : KeyOrder c cmp)
    (base : RemovePath.Inputs c d s) : Stored c d s h t.root t.rows := by
  have tree := a.tree order base
  let ⟨_, asc, pair, _⟩ := Tree.tree_laws _ _ _ _ tree
  refine ⟨t, rfl, rfl, tree, pair, asc order.trans, a.tracked, ?_⟩
  exact ((Decode.law.2.2 _ _ _ _ tree).1 _).trans (ite_eq_left (Nat.lt_succ_self h))

theorem commit {rs : List Request} {ids : List Page} {post : Store → Prop}
    (base : RemovePath.Inputs c d s)
    (verified : Verified c d s rs) (protect : Cascade.Protect d rs ids)
    (done : ∀ db, RemovePath.Inputs c (final d rs) db → post db) :
    Commit c d s rs ids post := by
  let ⟨db, ran, live, alloc, _, same⟩ := verified.2.2
  refine ⟨verified, protect, db, ran, live, alloc, ?_, done db ⟨base.1, alloc, live⟩⟩
  intro p h off
  let ⟨nd, loc⟩ := h
  exact same p (protect p nd loc off)

end TreeEdit
