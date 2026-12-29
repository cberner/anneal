-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateLawSpec
import UpdateOrder
import WriteCalls

namespace Update
open Spec Dispatch TreeFlow PageLog TreeEdit

variable {c : Config} {cmp : Compare} {d : Directory} {s db : Store}
  {h level : Nat} {t root : Option View} {k v : Bytes} {value : Option Bytes}
  {fixed : Bool}

theorem enterInsert (c : Config) (k v : Bytes) (before : Data) :
    Enter (operation c before) (Grow.initial c (.bytes k) (.bytes v) before) :=
  ⟨before, PlanDelete.allocator c, .token 5, tracking, rfl, rfl, rfl⟩

theorem enterRemove (c : Config) (k : Bytes) (before : Data) :
    deletion c k before :=
  ⟨before, PlanDelete.allocator c, .token 5, tracking, rfl, rfl, rfl⟩

theorem typed {w : Option Nat} (eq : fixed = true → w = Point.fieldWidth fixed)
    (ok : LeafEdit.accepts w k) : Point.typed fixed k := by
  intro yes
  subst fixed
  exact ok 8 (eq rfl)

-- Strengthening the conclusion preserves the byte log, frame,
-- progress and agreement for every backend satisfying the contract.
theorem strengthen {rs ids} {P Q : Store → Prop}
    (calls : Direct.Backed c d s rs ids P) (f : ∀ db, P db → Q db) :
    Direct.Backed c d s rs ids Q := by
  obtain ⟨checks, protect, db, ran, valid, free, frame, settled, post⟩ := calls
  exact ⟨checks, protect, db, ran, valid, free, frame, settled, f db post⟩

theorem output (fixed : Bool) (ord : KeyOrder c cmp)
    (pre : Valid c s h t) (post : Valid c db level root)
    {after : Option Child} {n : Nat} {old : Option Bytes}
    (same : root.map View.root = after.map Prod.fst)
    (size : (rows root).length = n) (bound : n < 2 ^ 64)
    (prior : lookup k (rows t) = old)
    (out : rows root = edit cmp k value (rows t)) :
    Output fixed c cmp s h t k value old db after n := by
  subst old
  refine ⟨level, root, same, size, bound, ?_, change ord pre post out⟩
  cases after with
  | none =>
    cases root with
    | none =>
      have zero : 0 = n := size
      subst n
      exact emptyCount fixed
    | some => cases same
  | some x => exact count fixed x.1 x.2.toNat n

theorem orderedBefore (ord : KeyOrder c cmp)
    {t : View} (base : Starts c d s h t) : ordered c t.rows :=
  (Tree.tree_laws _ _ _ _ base.2.1).2.1 ord.trans

-- The redistribution proof gives one split of the entire leaf order.
-- A split may move the boundary between the two lists arbitrarily.
theorem edited (ord : KeyOrder c cmp) {r xs ys}
    (before : ordered c xs) (after : ordered c ys)
    (eq : Edited k v r xs ys) :
    ys = edit cmp k (some v) xs := by
  obtain ⟨l, old, tail, rfl, rfl, kind⟩ := eq
  cases kind with
  | inl extra =>
    rw [extra.2, List.append_nil]
    exact (add ord after).2.symm
  | inr existing =>
    obtain ⟨w, eq⟩ := existing.2
    subst old
    rw [List.append_assoc] at before ⊢
    exact (atKey (v := w) ord before (some v)).2.symm

theorem dropped (ord : KeyOrder c cmp) {xs ys}
    (before : ordered c xs) (eq : Direct.Dropped k xs ys) :
    ys = edit cmp k none xs := by
  obtain ⟨l, w, r, rfl, rfl⟩ := eq
  exact (atKey (v := w) ord before none).2.symm

end Update
