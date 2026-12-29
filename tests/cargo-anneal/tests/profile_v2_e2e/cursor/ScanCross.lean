-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanSeek

namespace Scan
open Spec

variable {w : World} {c : Config} {s : Store} {d : Side}
variable {h : Nat} {t : View} {x y : Focus} {l r : List Entry}

def Has (d : Side) (tip : Tip) : Prop :=
  match d with
  | .front => tip.pos < tip.len
  | .back => 0 < tip.pos

def Spent (d : Side) (l r : List Entry) : Prop :=
  match d with
  | .front => r = []
  | .back => l = []

theorem AtGap.length (path : AtGap c s h t x l r) : x.path.length = h := by
  induction path with
  | here => rfl
  | via _ _ ih => exact congrArg Nat.succ ih

theorem AtGap.bounds (path : AtGap c s h t x l r) :
    x.tip.pos ≤ x.tip.len ∧ 0 < x.tip.len ∧ x.tip.len < 65536 := by
  induction path with
  | @here t l r data rows =>
    refine ⟨?_, List.length_pos_iff.mpr data.1, data.2.1⟩
    change l.length ≤ t.rows.length
    rw [rows, List.length_append]
    exact Nat.le_add_right _ _
  | via _ _ ih => exact ih

theorem pageOfChild {vs : List View} {u : View} {p : Page}
    (child : u ∈ vs) (inside : p ∈ u.pages) : p ∈ vs.flatMap View.pages := by
  induction child with
  | head => rw [List.flatMap_cons]; exact List.mem_append_left _ inside
  | tail _ _ ih => rw [List.flatMap_cons]; exact List.mem_append_right _ ih

theorem AtGap.member (path : AtGap c s h t x l r) : x.tip.page ∈ t.pages := by
  induction path with
  | here => exact .head _
  | @via _ t a u b _ x _ _ level _ ih =>
    apply List.Mem.tail
    rw [level.below]
    exact pageOfChild (List.mem_append_right a (.head _)) ih

private theorem Down.extreme {g : Gap Bytes} {p : Page}
    (down : Down w g p x) :
    (g = .start → x.tip.pos = 0) ∧ (g = .past → x.tip.pos = x.tip.len) := by
  induction down with
  | tip _ _ slot =>
    cases slot <;> constructor <;> intro eq <;> cases eq <;> rfl
  | step _ _ _ _ _ _ ih => exact ih

-- If a subtree has no sibling in the chosen direction, continue at the
-- parent. If the subtree has one, its own walk never inspects that parent.
private def liftResult (a : List Frame) (extra : Option (List Frame × Page)) :
    Option (List Frame × Page) → Option (List Frame × Page)
  | none => extra
  | some (pre, p) => some (a ++ pre, p)

private theorem Swing.extend {a b : List Frame} {result extra}
    (inside : Swing w d b result) (outside : Swing w d a extra) :
    Swing w d (a ++ b) (liftResult a extra result) := by
  induction inside with
  | root => rw [List.append_nil]; exact outside
  | skip load fields index stop _ ih =>
    rw [← List.append_assoc]
    exact .skip load fields index stop ih
  | found load fields index go next child =>
    simp only [liftResult, ← List.append_assoc]
    exact .found load fields index go next child

private theorem Swing.start {a b : List Frame} {p : Page}
    (inside : Swing w d b (some (a, p))) (f : Frame) :
    Swing w d (f :: b) (some (f :: a, p)) := by
  generalize eq : some (a, p) = result at inside
  induction inside with
  | root => cases eq
  | skip load fields index stop _ ih => exact .skip load fields index stop (ih eq)
  | @found pre _ _ _ _ _ _ _ _ load fields index go next child =>
    cases eq
    exact .found (a := f :: pre) load fields index go next child

theorem exists_last {α : Type} {xs : List α} (ne : xs ≠ []) :
    ∃ a u, xs = a ++ [u] := by
  have rev : xs.reverse ≠ [] := fun eq => ne (List.reverse_eq_nil_iff.mp eq)
  let ⟨u, a, eq⟩ := List.exists_cons_of_ne_nil rev
  have same := congrArg List.reverse eq
  rw [List.reverse_reverse, List.reverse_cons] at same
  exact ⟨a.reverse, u, same⟩

def AdjacentGap (w : World) (d : Side) (h : Nat) (t : View) (x : Focus)
    (l r : List Entry) : Prop :=
  (Spent d l r ∧ Swing w d x.path none) ∨
    ∃ y, Move w d x (some y) ∧ Has d y.tip ∧ AtGap w.cfg w.store h t y l r

-- On a successful crossing the same two lists describe the new root
-- gap. At an outermost leaf the reverse search reaches the root.
theorem crossing (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (path : AtGap w.cfg w.store h t x l r) (endLeaf : ¬ Has d x.tip) :
    AdjacentGap w d h t x l r := by
  induction path with
  | @here t l r data rows =>
    left
    refine ⟨?_, .root⟩
    cases d with
    | front =>
      change ¬ l.length < t.rows.length at endLeaf
      rw [rows, List.length_append] at endLeaf
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
        (Nat.le_of_add_le_add_left (Nat.le_of_not_gt endLeaf)))
    | back =>
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
        (Nat.le_of_not_gt endLeaf))
  | @via h t a u b ks x l r level path ih =>
    let f : Frame := ⟨t.root, a.length⟩
    cases ih endLeaf with
    | inr moved =>
      let ⟨y, move, available, inside⟩ := moved
      cases move with
      | go up down =>
        exact .inr ⟨_, .go (up.start f) down, available, .via level inside⟩
    | inl no =>
      let ⟨spent, up⟩ := no
      let ⟨page, used, load, fields⟩ := level.images
      have idx : a.length < ((a ++ u :: b).map View.root).length := by
        rw [List.length_map, List.length_append, List.length_cons]
        exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
      cases d with
      | front =>
        change r = [] at spent
        subst r
        cases b with
        | nil =>
          have eq : a.length + 1 = ((a ++ [u]).map View.root).length := by
            rw [List.length_map, List.length_append]
            rfl
          have out : Swing w .front [f] none :=
            .skip (a := []) load fields idx (.last eq) .root
          exact .inl ⟨rfl, up.extend out⟩
        | cons v vs =>
          have next : (a ++ u :: v :: vs)[a.length + 1]? = some v := by
            rw [List.getElem?_append_right (Nat.le_add_right a.length 1), Nat.add_sub_cancel_left]
            rfl
          let ⟨atV, bytes⟩ := child_bytes fields next
          let ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atV
          have out : Swing w .front [f] (some ([⟨t.root, a.length + 1⟩], v.root)) :=
            .found (a := []) load fields idx (.next lt) atV bytes
          have tree := level.children v (List.mem_of_getElem? next)
          let ⟨y, gap, down⟩ :=
            seek_cut ord route tree (l := []) (r := v.rows) rfl (cut_start _ _)
          have stay : y.tip.pos < y.tip.len := by
            rw [down.extreme.1 rfl]
            exact gap.bounds.2.1
          have step : Level w.cfg w.store h t ((a ++ [u]) ++ v :: vs) ks := by
            rw [List.append_assoc]
            exact level
          refine .inr ⟨_, .go (up.extend out) down, stay, ?_⟩
          have path' := AtGap.via step gap
          rw [Tree.contents_append, Tree.contents_one, List.append_nil,
            List.length_append, path.rows, List.append_nil] at path'
          rw [Tree.contents_cons]
          exact path'
      | back =>
        change l = [] at spent
        subst l
        cases a with
        | nil =>
          have out : Swing w .back [f] none :=
            .skip (a := []) load fields idx (.first rfl) .root
          exact .inl ⟨rfl, up.extend out⟩
        | cons v vs =>
          let ⟨pre, last, eq⟩ := exists_last (xs := v :: vs) (List.cons_ne_nil _ _)
          rw [eq] at level fields idx
          have next : ((pre ++ [last]) ++ u :: b)[pre.length]? = some last := by
            rw [List.append_assoc]
            exact at_child pre (u :: b) last
          let ⟨atV, bytes⟩ := child_bytes fields next
          have prev : (pre ++ [last]).length = pre.length + 1 := by
            rw [List.length_append]; rfl
          have out : Swing w .back [⟨t.root, (pre ++ [last]).length⟩]
              (some ([⟨t.root, pre.length⟩], last.root)) :=
            .found (a := []) load fields idx (.prev prev) atV bytes
          have tree := level.children last (List.mem_of_getElem? next)
          let ⟨y, gap, down⟩ := seek_cut ord route tree (l := last.rows) (r := [])
            (List.append_nil _).symm (cut_past _ _)
          have stay : 0 < y.tip.pos := by
            rw [down.extreme.2 rfl]
            exact gap.bounds.2.1
          rw [eq]
          refine .inr ⟨_, .go (up.extend out) down, stay, ?_⟩
          rw [List.append_assoc] at level
          have path' := AtGap.via (a := pre) (b := u :: b) level gap
          rw [Tree.contents_cons, path.rows, List.nil_append, List.nil_append] at path'
          rw [Tree.contents_append, Tree.contents_one, List.append_nil]
          exact path'

theorem AtGap.unread (path : AtGap c s h t x l r) (has : Has .front x.tip) :
    r ≠ [] := by
  induction path with
  | @here t l r data rows =>
    change l.length < t.rows.length at has
    intro eq
    rw [rows, eq, List.append_nil] at has
    exact Nat.lt_irrefl _ has
  | via _ _ ih =>
    intro eq
    exact ih has (List.append_eq_nil_iff.mp eq).1

end Scan
