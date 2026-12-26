-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeForest
import Map

namespace TreeEdit
open Spec PageLog TreeFlow

variable {c : Config} {d : Directory} {h : Nat} {pins : List Page}
  {p q : Page} {k : Bytes} {l r : List Entry} {out : Option Node}
  {ps qs : List Page} {ks js : List Bytes}

def Between (c : Config) (l : List Entry) (k : Bytes) (r : List Entry) :=
  (∀ x, x ∈ l → x.1 = k ∨ c.lt x.1 k) ∧ ∀ y, y ∈ r → c.lt k y.1

theorem Boundary.between {pick : Separator} (a : Boundary pick l r k)
    (tr : Transitive c) (sep : Separates c pick)
    (asc : ordered c (l ++ r)) (first : l ≠ []) (last : r ≠ []) :
    Between c l k r := by
  obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil last
  let x := l.getLast first
  have atX : l.getLast? = some x := List.getLast?_eq_some_getLast first
  have eq := a x b atX rfl
  subst k
  let ⟨low, high, _⟩ := sep _ _ (MapProof.across asc
    (List.mem_of_getLast? atX) (.head _))
  refine ⟨Tree.through_last tr
    (List.Pairwise.sublist (List.sublist_append_left _ _) asc) atX low, ?_⟩
  intro y hy
  cases hy with
  | head => exact high
  | tail _ m =>
    have after := List.Pairwise.sublist (List.sublist_append_right _ _) asc
    exact tr _ _ _ high ((List.pairwise_cons.mp after).1 _ m)

theorem At.fresh (a : At c d pins h p l) (f : Fresh d q) :
    At c (put d q out) pins h p l := by
  obtain ⟨t, rfl, rfl, ok⟩ := a
  exact ⟨_, rfl, rfl, ok.fresh f⟩

theorem At.pair (a : At c d pins h p l) (b : At c d pins h q r)
    (bound : Between c l k r) : Forest c d pins h [p, q] [k] (l ++ r) := by
  obtain ⟨v, rfl, rfl, left⟩ := a
  obtain ⟨w, rfl, rfl, right⟩ := b
  refine ⟨[v,w], rfl, .next bound.1 ?_ (.last _), ?_, ?_⟩
  · rw [Tree.contents_one]
    exact bound.2
  · rw [Tree.contents_cons, Tree.contents_one]
  · intro t m
    cases m with
    | head => exact left
    | tail _ last =>
      cases List.eq_of_mem_singleton last
      exact right

theorem Forest.join (a : Forest c d pins h ps ks l)
    (b : Forest c d pins h qs js r) (tr : Transitive c) (bound : Between c l k r) :
    Forest c d pins h (ps ++ qs) (ks ++ k :: js) (l ++ r) := by
  obtain ⟨vs, rfl, left, rfl, first⟩ := a
  obtain ⟨ws, rfl, right, rfl, last⟩ := b
  refine ⟨vs ++ ws, List.map_append, Tree.join_children tr left right
    (fun v m => (first v m).rows) bound, Tree.contents_append _ _, ?_⟩
  intro v mem
  cases List.mem_append.mp mem with
  | inl m => exact first v m
  | inr m => exact last v m

-- Promote an existing separator on a branch split. Neither output
-- stores it, and the left side gets exactly one more child than key.
theorem Forest.split {b : Parts} {xs : List Entry} {g j : Rebuild.Grant}
    (a : Forest c d pins h b.pages b.keys xs) (tr : Transitive c)
    (hold : Reserved d pins) (enough : 3 ≤ b.keys.length)
    (one : Fresh d g.p)
    (two : Fresh (PageLog.advance d (Lift.left b g)) j.p) :
    Forest c (final d [Lift.left b g, Lift.right b j]) pins (h + 1)
      [g.p, j.p] [RemovePath.middle b] xs := by
  obtain ⟨vs, roots, part, rfl, all⟩ := a
  let ⟨_, _, key, pos, left, right, bound, rows⟩ :=
    (Tree.branch_laws c tr).1 vs b.keys part (fun v m => (all v m).rows) enough
  let i := Lift.mid b
  have l : Forest c d pins h (b.pages.take (i + 1)) (Lift.leftKeys b)
      (contents (vs.take (i + 1))) :=
    ⟨_, by rw [← roots, List.map_take]; rfl, left, rfl,
      fun v m => all v (List.mem_of_mem_take m)⟩
  have r : Forest c d pins h (b.pages.drop (i + 1)) (Lift.rightKeys b)
      (contents (vs.drop (i + 1))) :=
    ⟨_, by rw [← roots, List.map_drop]; rfl, right, rfl,
      fun v m => all v (List.mem_of_mem_drop m)⟩
  have eq : RemovePath.middle b = key := by
    unfold RemovePath.middle Lift.mid
    rw [pos]
    rfl
  rw [eq, ← rows]
  exact ((l.allocate hold one).fresh two).pair
    ((r.fresh one).allocate (hold.keep one) two) bound

end TreeEdit
