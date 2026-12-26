-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeBoundary

namespace TreeEdit
open Spec PageLog

variable {c : Config} {d : Directory} {h : Nat} {pins ps : List Page}
  {lo hi ks js : List Bytes} {l r vs ws : List View} {xs ys : List Entry}

-- Each new row either came from the replaced slots or its key belongs
-- between the separators retained on both sides of the replacement.
def FitsGap (c : Config) (lo hi : List Bytes) (xs ys : List Entry) :=
  ∀ y, y ∈ ys → y ∈ xs ∨
    (∀ k, k ∈ lo → c.lt k y.1) ∧ (∀ k, k ∈ hi → y.1 = k ∨ c.lt y.1 k)

theorem fitsSlot {q : Bytes} {hit : Bool}
    (slot : Located c (lo ++ hi) q lo.length hit)
    (added : ∀ y, y ∈ ys → y ∈ xs ∨ y.1 = q) :
    FitsGap c lo hi xs ys := by
  intro y hy
  cases added y hy with
  | inl a => exact .inl a
  | inr eq =>
    rw [eq]
    right
    constructor
    · intro k hk
      let ⟨i, pos⟩ := List.getElem?_of_mem hk
      let ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp pos
      exact slot.2.2.1 i k ((List.getElem?_append_left lt).trans pos) lt
    · intro k hk
      let ⟨i, pos⟩ := List.getElem?_of_mem hk
      have ge := Nat.le_add_right lo.length i
      have seen : (lo ++ hi)[lo.length + i]? = some k := by
        rw [List.getElem?_append_right ge, Nat.add_sub_cancel_left, pos]
      cases slot.2.2.2 _ k seen ge with
      | inl e => exact .inl e.1.symm
      | inr lt => exact .inr lt

theorem arity (p : Partition c vs ks) : vs.length = ks.length + 1 := by
  induction p with
  | last => rfl
  | next _ _ _ ih => exact congrArg Nat.succ ih

private theorem replaceFirst (tr : Transitive c)
    (part : Partition c (vs ++ r) (ks ++ hi)) (old : live (vs ++ r))
    (count : vs.length = ks.length + 1)
    (new : Partition c ws js) (alive : live ws)
    (ok : FitsGap c [] hi (contents vs) (contents ws)) :
    Partition c (ws ++ r) (js ++ hi) := by
  cases hi with
  | nil =>
    have n := arity part
    rw [List.length_append, List.append_nil, count] at n
    have empty := List.eq_nil_of_length_eq_zero (Nat.add_left_cancel
      (n.trans (Nat.add_zero _).symm))
    rw [empty, List.append_nil, List.append_nil]
    exact new
  | cons k hi =>
    have len : ks.length < (ks ++ k :: hi).length := by
      rw [List.length_append, List.length_cons]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    let ⟨key, pos, _, tail, bound, _⟩ :=
      Tree.split_children tr part old ks.length len
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at pos
    cases pos
    have suffixEq : (ks ++ k :: hi).drop (ks.length + 1) = hi := by
      rw [← List.drop_drop, List.drop_left]
      rfl
    rw [suffixEq, ← count, List.drop_left] at tail
    rw [← count, List.take_left, List.drop_left] at bound
    refine Tree.join_children tr new tail alive ⟨?_, bound.2⟩
    intro y m
    cases ok y m with
    | inl fromOld => exact bound.1 y fromOld
    | inr fresh => exact fresh.2 k (.head _)

theorem pop {v : View} {k : Bytes}
    (part : Partition c (v :: vs) (k :: ks)) :
    (∀ e, e ∈ v.rows → e.1 = k ∨ c.lt e.1 k) ∧
    (∀ e, e ∈ contents vs → c.lt k e.1) ∧ Partition c vs ks := by
  cases part with
  | next left right tail => exact ⟨left, right, tail⟩

-- Replace an arbitrary contiguous run, retaining the separator after
-- the run if there is one. The new run can be longer or shorter.
theorem replacePartition (tr : Transitive c)
    (part : Partition c (l ++ (vs ++ r)) (lo ++ (ks ++ hi)))
    (old : live (l ++ (vs ++ r))) (before : l.length = lo.length)
    (count : vs.length = ks.length + 1)
    (new : Partition c ws js) (alive : live ws)
    (ok : FitsGap c lo hi (contents vs) (contents ws)) :
    Partition c (l ++ (ws ++ r)) (lo ++ (js ++ hi)) := by
  induction l generalizing lo with
  | nil =>
    cases lo with
    | nil =>
      rw [List.nil_append, List.nil_append] at part ⊢
      exact replaceFirst tr part old count new alive ok
    | cons => cases before
  | cons v l ih =>
    cases lo with
    | nil => cases before
    | cons k lo =>
      rw [List.cons_append, List.cons_append] at part ⊢
      let ⟨left, right, tail⟩ := pop part
      refine .next left ?_ (ih tail (fun t m => old t (.tail _ m))
        (Nat.succ.inj before) ?_)
      · intro y m
        rw [Tree.contents_append, Tree.contents_append] at m right
        cases List.mem_append.mp m with
        | inl first => exact right y (List.mem_append.mpr (.inl first))
        | inr rest =>
          cases List.mem_append.mp rest with
          | inr last =>
            exact right y (List.mem_append.mpr
              (.inr (List.mem_append.mpr (.inr last))))
          | inl middle =>
            cases ok y middle with
            | inl fromOld =>
              exact right y (List.mem_append.mpr
                (.inr (List.mem_append.mpr (.inl fromOld))))
            | inr fresh => exact fresh.1 k (.head _)
      · intro y m
        cases ok y m with
        | inl a => exact .inl a
        | inr a => exact .inr ⟨fun k mem => a.1 k (.tail _ mem), a.2⟩

theorem Forest.replace (new : Forest c d pins h ps js ys) (tr : Transitive c)
    (part : Partition c (l ++ (vs ++ r)) (lo ++ (ks ++ hi)))
    (old : live (l ++ (vs ++ r))) (before : l.length = lo.length)
    (count : vs.length = ks.length + 1)
    (ok : FitsGap c lo hi (contents vs) ys)
    (kept : ∀ v, v ∈ l ++ r → Safe c d pins h v) :
    Forest c d pins h (l.map View.root ++ ps ++ r.map View.root)
      (lo ++ js ++ hi) (contents l ++ ys ++ contents r) := by
  obtain ⟨ws, rfl, sub, rfl, all⟩ := new
  refine ⟨l ++ (ws ++ r), ?_, ?_, ?_, ?_⟩
  · rw [List.map_append, List.map_append, List.append_assoc]
  · rw [List.append_assoc]
    exact replacePartition tr part old before count sub
      (fun v m => (all v m).rows) ok
  · rw [Tree.contents_append, Tree.contents_append, List.append_assoc]
  · intro v m
    cases List.mem_append.mp m with
    | inl a => exact kept v (List.mem_append.mpr (.inl a))
    | inr a =>
      cases List.mem_append.mp a with
      | inl b => exact all v b
      | inr b => exact kept v (List.mem_append.mpr (.inr b))

end TreeEdit
