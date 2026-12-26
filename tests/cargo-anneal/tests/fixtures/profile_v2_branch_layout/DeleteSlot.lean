-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeleteResult

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Repair TreeFlow.RemovePath

-- Relate the arguments of apply_child_deletion_result to the parent
-- and the slot that made the recursive call.
structure Link (f : Slot) (w : Parent) (p : Page) : Prop where
  index : f.lo.length = w.i
  pages : f.pages = w.a.ps
  keys : f.keys = w.a.ks
  child : f.v.root = p

-- Available after the recursive call. A sibling can be consulted in
-- either store, since the recursive writes did not touch its pages.
structure Context (f : Slot) (w : Parent) (p : Page) (d e : Directory)
    (pins : List Page) (h : Nat) (t : View) : Prop where
  opened : f.Open w.c d pins h t
  link : Link f w p
  root : w.parent = t.root
  off : w.parent ∉ pins
  held : Reserved e (w.parent :: pins)
  old : e w.parent = some (.branch w.a.ps w.a.ks)
  same : ∀ v, v ∈ f.l ++ f.r → ∀ q, q ∈ v.pages → e q = d q
  count : 2 ≤ w.n
  data : ∃ s, Present w.c s d

variable {f : Slot} {w : Parent} {p : Page} {t : View}
  {d e : Directory} {pins : List Page} {h : Nat}

theorem Context.kept (a : Context f w p d e pins h t) :
    f.Kept w.c e (w.parent :: pins) h := by
  intro v m
  have safe := a.opened.children _ (Slot.other m)
  rw [a.root]
  exact safe.move (a.same _ m) safe.free

theorem Link.size (a : Link f w p) (ok : f.Open w.c d pins h t) :
    w.n = f.lo.length + f.hi.length + 1 := by
  rw [Parent.n, ← a.pages, Slot.pages, List.length_map, arity ok.part,
    Slot.keys, List.length_append]

theorem lastItem {α : Type} {xs : List α} (ne : xs ≠ []) :
    ∃ first x, xs = first ++ [x] := by
  induction xs with
  | nil => exact False.elim (ne rfl)
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨[], x, rfl⟩
    | cons y ys =>
      obtain ⟨l, a, eq⟩ := ih (List.cons_ne_nil _ _)
      exact ⟨x :: l, a, congrArg (x :: ·) eq⟩

-- Project the skipped pair onto its page number or key. The input
-- position still advances when the corresponding output is absent.
private theorem noSkip {α β : Type} (read : Nat → α → β) (project : β → α)
    (law : ∀ i x, project (read i x) = x) (n i : Nat) (xs : List α)
    (past : n + xs.length ≤ i ∨ i < n) :
    (exceptAt read i n xs).map project = xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at past
    have ne : n ≠ i := by
      cases past with
      | inl le =>
        exact Nat.ne_of_lt (Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) le))
      | inr lt => exact Ne.symm (Nat.ne_of_lt lt)
    rw [exceptAt, ite_eq_right ne, List.map_cons, law, ih]
    exact past.imp_right Nat.lt_succ_of_lt

private theorem skip {α β : Type} (read : Nat → α → β) (project : β → α)
    (law : ∀ i x, project (read i x) = x)
    (n i : Nat) (l : List α) (x : α) (r : List α) (atI : n + l.length = i) :
    (exceptAt read i n (l ++ x :: r)).map project = l ++ r := by
  induction l generalizing n with
  | nil =>
    change n = i at atI
    subst i
    rw [List.nil_append, exceptAt, ite_eq_left rfl, List.nil_append]
    exact noSkip read project law _ _ _ (.inr (Nat.lt_succ_self _))
  | cons y l ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at atI
    have ne : n ≠ i := Nat.ne_of_lt
      (Nat.lt_of_lt_of_eq (Nat.lt_of_succ_le (Nat.le_add_right _ _)) atI)
    rw [List.cons_append, exceptAt, ite_eq_right ne, List.map_cons, law, ih _ atI]
    rfl

theorem Context.withoutPages (a : Context f w p d e pins h t) :
    w.without.pages = (f.l ++ f.r).map View.root := by
  change (exceptAt w.skip w.i 0 w.a.ps).map Prod.fst = _
  rw [← a.link.pages, Slot.pages, Slot.views, List.map_append, List.map_cons,
    List.map_append]
  exact skip _ _ (fun _ _ => rfl) _ _ _ _ _
    ((Nat.zero_add _).trans ((List.length_map _).trans
      (a.opened.left.trans a.link.index)))

private theorem following {c : Config} {l r : List View} {lo hi : List Bytes}
    {k : Bytes} {v : View}
    (part : Partition c (l ++ v :: r) (lo ++ k :: hi)) (len : l.length = lo.length) :
    Partition c (l ++ r) (lo ++ hi) := by
  induction l generalizing lo with
  | nil =>
    cases lo with
    | cons => cases len
    | nil => exact (pop (v := v) (vs := r) (k := k) (ks := hi) part).2.2
  | cons x l ih =>
    cases lo with
    | nil => cases len
    | cons b lo =>
      rw [List.cons_append, List.cons_append] at part ⊢
      let ⟨left, right, tail⟩ := pop part
      refine .next left ?_ (ih tail (Nat.succ.inj len))
      intro y m
      rw [Tree.contents_append] at m right
      apply right
      rw [Tree.contents_cons]
      exact List.mem_append.mpr ((List.mem_append.mp m).imp_right
        (List.mem_append_right _))

theorem projectKeys (xs : List Bytes) : xs.map id = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

theorem Context.without (a : Context f w p d e pins h t)
    (tr : Transitive w.c) :
    Forest w.c e (w.parent :: pins) h w.without.pages w.without.keys
      (f.surround []) := by
  refine ⟨f.l ++ f.r, a.withoutPages.symm, ?_, ?_, a.kept⟩
  · have count := a.link.size a.opened
    have part := a.opened.part
    have width := a.opened.left
    have index := a.link.index
    have keys := a.link.keys
    unfold Slot.keys at keys part
    unfold Slot.views at part
    change Partition _ _ (exceptAt (fun _ k => k) w.i 0 w.kept)
    have n : w.n - 1 = f.lo.length + f.hi.length := by rw [count, Nat.add_sub_cancel]
    cases hi : f.hi with
    | cons x xs =>
      rw [hi] at keys n part
      have ne : w.i ≠ w.n - 1 := by
        rw [← index, n, List.length_cons]
        exact Nat.ne_of_lt (Nat.lt_add_of_pos_right (Nat.succ_pos _))
      have kept : w.kept = f.lo ++ x :: xs := by
        rw [Parent.kept, Parent.endKey, ite_eq_right ne, ← keys,
          n, ← List.length_append, List.take_length]
      have result := skip (fun _ (k : Bytes) => k) id (fun _ _ => rfl)
        0 w.i f.lo x xs ((Nat.zero_add _).trans index)
      rw [projectKeys] at result
      rw [kept, result]
      exact following part width
    | nil =>
      have right := a.opened.right
      rw [hi] at right n keys part
      rw [List.length_nil, Nat.add_zero] at n
      rw [List.append_nil] at keys part
      have last : w.i = w.n - 1 := index.symm.trans n.symm
      have nonempty : f.lo ≠ [] := by
        intro bad
        have many := a.count
        rw [count, hi, bad] at many
        exact (by decide : ¬2 ≤ 0 + 0 + 1) many
      obtain ⟨pre, x, split⟩ := lastItem nonempty
      have size : f.lo.length = pre.length + 1 := by
        rw [split, List.length_append]; rfl
      have kept : w.kept = pre := by
        rw [Parent.kept, Parent.endKey, ite_eq_left last, ← keys,
          show w.n - 2 = w.n - 1 - 1 from (Nat.sub_sub _ 1 1).symm,
          n, size, Nat.add_sub_cancel, split, List.take_left]
      have result := noSkip (fun _ (k : Bytes) => k) id (fun _ _ => rfl)
        0 w.i pre (.inl (by rw [Nat.zero_add, ← index, size]; exact Nat.le_succ _))
      rw [projectKeys] at result
      rw [kept, result, List.eq_nil_of_length_eq_zero right, List.append_nil]
      rw [split] at part
      have alive := a.opened.live
      let ⟨_, _, left, _⟩ := Tree.split_children tr part alive pre.length
        (by rw [List.length_append]; exact Nat.lt_succ_self _)
      rw [size] at width
      rw [← width, List.take_left, List.take_left] at left
      exact left
  · rw [Slot.surround, List.append_nil, Tree.contents_append]

end TreeEdit
