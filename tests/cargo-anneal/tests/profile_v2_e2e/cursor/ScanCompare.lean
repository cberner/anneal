-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanCross

namespace Scan
open Spec

variable {c : Config} {s : Store} {h : Nat} {t : View} {x y : Focus}
variable {l r m n : List Entry}

-- The zipped path comparison stops at the first unequal pair of indices.
inductive PathLess : List Frame → List Frame → Prop where
  | first {p i j a b} (lt : i < j) :
      PathLess (⟨p, i⟩ :: a) (⟨p, j⟩ :: b)
  | later {a b} (f) (rest : PathLess a b) : PathLess (f :: a) (f :: b)

private theorem later_child {a b a' b' : List View} {u v : View}
    (same : a ++ u :: b = a' ++ v :: b') (lt : a.length < a'.length) :
    ∃ mid, a' = a ++ u :: mid ∧ b = mid ++ v :: b' := by
  cases between same with
  | inl first =>
    let ⟨tail, eq, right⟩ := first
    cases tail with
    | nil =>
      rw [eq, List.append_nil] at lt
      exact False.elim (Nat.lt_irrefl _ lt)
    | cons head mid =>
      rw [List.cons_append] at right
      cases right
      exact ⟨mid, eq, rfl⟩
  | inr second =>
    let ⟨tail, eq, _⟩ := second
    rw [eq, List.length_append] at lt
    exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) lt)

private theorem distinct {p q : Page} (apart : separate p q) : p ≠ q := by
  intro eq
  subst q
  have inside : p.start < p.stop := by
    unfold Page.start Page.stop
    rw [Nat.succ_mul]
    exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
  cases apart with
  | inl different => exact different rfl
  | inr split => exact Nat.not_le_of_gt inside (split.elim id id)

-- Distinct siblings occupy disjoint pages. The left gap has at most the
-- rank of the right gap. They can have equal rank at a leaf boundary.
private theorem different {a b a' b' : List View} {u v : View} {ks : List Bytes}
    (level : Level c s h t (a ++ u :: b) ks)
    (same : a ++ u :: b = a' ++ v :: b') (lt : a.length < a'.length)
    (left : AtGap c s h u x l r) (right : AtGap c s h v y m n) :
    x.tip.page ≠ y.tip.page ∧ r ++ contents b ≠ [] ∧
    (contents a ++ l).length ≤ (contents a' ++ m).length ∧
    (Has .front x.tip → (contents a ++ l).length < (contents a' ++ m).length) := by
  let ⟨mid, ahead, tail⟩ := later_child same lt
  subst a'
  subst b
  have member : v ∈ mid ++ v :: b' := List.mem_append_right _ (.head _)
  have live := level.valid v (List.mem_append_right _ (.tail _ member))
  have pages := (List.pairwise_cons.mp level.disjoint).2
  rw [level.below, List.flatMap_append, List.flatMap_cons] at pages
  have split := acrossAppend (afterAppend pages)
  have sep := split _ left.member _ (pageOfChild member right.member)
  refine ⟨distinct sep, ?_, ?_⟩
  · intro eq
    rw [Tree.contents_append, Tree.contents_cons] at eq
    exact live (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp
      (List.append_eq_nil_iff.mp eq).2).2).1
  · simp only [Tree.contents_append, Tree.contents_cons, left.rows,
      List.append_assoc, List.length_append]
    have le := Nat.le_add_right r.length ((contents mid).length + m.length)
    constructor
    · exact Nat.add_le_add_left (Nat.le_add_right _ _) _
    · intro has
      have pos := Nat.lt_of_lt_of_le (List.length_pos_iff.mpr (left.unread has)) le
      exact Nat.add_lt_add_left (Nat.lt_add_of_pos_right pos) _

-- Both implications are necessary. A front at the end of the entire
-- tree cannot have a later sibling, so normalization there is a no-op.
def Ahead (x y : Focus) (l r m : List Entry) : Prop :=
  x.tip.page ≠ y.tip.page ∧ PathLess x.path y.path ∧ r ≠ [] ∧
  l.length ≤ m.length ∧ (Has .front x.tip → l.length < m.length)

private theorem Ahead.up (ahead : Ahead x y l r m) (f : Frame)
    (before after : List Entry) :
    Ahead ⟨f :: x.path, x.tip⟩ ⟨f :: y.path, y.tip⟩
      (before ++ l) (r ++ after) (before ++ m) := by
  let ⟨ne, path, unread, le, lt⟩ := ahead
  refine ⟨ne, .later _ path, fun eq => unread (List.append_eq_nil_iff.mp eq).1, ?_⟩
  rw [List.length_append, List.length_append]
  exact ⟨Nat.add_le_add_left le _, fun h => Nat.add_lt_add_left (lt h) _⟩

theorem compare_gaps (left : AtGap c s h t x l r) (right : AtGap c s h t y m n) :
    (x.tip.page = y.tip.page ∧ (x.tip.pos < y.tip.pos ↔ l.length < m.length)) ∨
    Ahead x y l r m ∨ Ahead y x m n l := by
  induction left generalizing y m n with
  | here =>
    cases right with
    | here => exact .inl ⟨rfl, Iff.rfl⟩
  | @via h t a u b ks x l r level left ih =>
    cases right with
    | @via _ _ a' v b' _ y m n level' right =>
      have same := level.same level'
      cases Nat.lt_trichotomy a.length a'.length with
      | inl lt =>
        let ⟨ne, rest⟩ := different level same lt left right
        exact .inr (.inl ⟨ne, .first lt, rest⟩)
      | inr ge =>
        cases ge with
        | inr gt =>
          let ⟨ne, rest⟩ := different level' same.symm gt right left
          exact .inr (.inr ⟨ne, .first gt, rest⟩)
        | inl eq =>
          let ⟨pre, suf⟩ := List.append_inj same eq
          cases pre
          cases suf
          cases ih right with
          | inl hit =>
            left
            rw [List.length_append, List.length_append, Nat.add_lt_add_iff_left]
            exact hit
          | inr diff =>
            right
            exact diff.imp (fun h => h.up _ _ _) (fun h => h.up _ _ _)

end Scan
