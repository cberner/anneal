-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanEnsure

namespace Scan
open Spec

variable {w : World} {d : Side} {x y : Focus} {h : Nat} {t : View}
variable {l r : List Entry}

def direction : Side → Method
  | .front => .forward
  | .back => .backward

private theorem end_of_tree (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (how : Settle w d x x false)
    (depth : x.path.length ≤ 128) (root : Page) (past : List Page) :
    CursorResult w (direction d) root x [] past absent x := by
  cases ensure width how depth depth root past with
  | inl ok =>
    let ⟨done, proof⟩ := ok
    cases d <;> exact .inl ⟨done, .call proof rfl (.done rfl)⟩
  | inr fail =>
    let ⟨done, q, path, bad, proof⟩ := fail
    cases d <;> exact .inr ⟨done, q, path, bad, .call proof rfl (.done rfl)⟩

private theorem next_entry (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (how : Settle w .front x y true) (has : Has .front y.tip)
    (depth : x.path.length ≤ 128) (depth' : y.path.length ≤ 128)
    (path : AtGap w.cfg w.store h t y l r) (past : List Page) :
    ∃ e tail z g, r = e :: tail ∧ AtGap w.cfg w.store h t z (l ++ [e]) tail ∧
      Backed w g e ∧ CursorResult w .forward t.root x [] past (present g.data) z := by
  let ⟨e, tail, eq, row, next⟩ := path.next has
  let ⟨g, backed, entry⟩ := get_entry width row (y.tip.pos + 1)
  refine ⟨e, tail, _, g, eq, next, backed, ?_⟩
  cases ensure width how depth depth' t.root past with
  | inl ok =>
    let ⟨done, proof⟩ := ok
    have small : y.tip.pos + 1 < 2 ^ 64 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt has path.bounds.2.2) (by decide)
    exact .inl ⟨done, .call proof rfl (.check (Nat.not_le_of_gt small)
      (.call (entry (.live done)) rfl (.done rfl)))⟩
  | inr fail =>
    let ⟨done, q, path, bad, proof⟩ := fail
    exact .inr ⟨done, q, path, bad, .call proof rfl (.done rfl)⟩

private theorem prev_entry (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (how : Settle w .back x y true) (has : Has .back y.tip)
    (depth : x.path.length ≤ 128) (depth' : y.path.length ≤ 128)
    (path : AtGap w.cfg w.store h t y l r) (past : List Page) :
    ∃ e pre z g, l = pre ++ [e] ∧ AtGap w.cfg w.store h t z pre (e :: r) ∧
      Backed w g e ∧ CursorResult w .backward t.root x [] past (present g.data) z := by
  let ⟨e, pre, eq, row, next⟩ := path.prev has
  let ⟨g, backed, entry⟩ := get_entry width row (y.tip.pos - 1)
  refine ⟨e, pre, _, g, eq, next, backed, ?_⟩
  cases ensure width how depth depth' t.root past with
  | inl ok =>
    let ⟨done, proof⟩ := ok
    exact .inl ⟨done, .call proof rfl (.check (Nat.not_lt_of_ge has)
      (.call (entry (.live done)) rfl (.done rfl)))⟩
  | inr fail =>
    let ⟨done, q, path, bad, proof⟩ := fail
    exact .inr ⟨done, q, path, bad, .call proof rfl (.done rfl)⟩

theorem AtGap.depth (path : AtGap w.cfg w.store h t x l r) (small : h ≤ 128) :
    x.path.length ≤ 128 := path.length ▸ small

theorem next (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (small : h ≤ 128) (path : AtGap w.cfg w.store h t x l r)
    (past : List Page) :
    (r = [] ∧ CursorResult w .forward t.root x [] past absent x) ∨
    ∃ e tail z g, r = e :: tail ∧ AtGap w.cfg w.store h t z (l ++ [e]) tail ∧
      Backed w g e ∧ CursorResult w .forward t.root x [] past (present g.data) z := by
  cases settle ord route path .front with
  | inl stop =>
    exact .inl ⟨stop.1, end_of_tree width stop.2 (path.depth small) t.root past⟩
  | inr ready =>
    let ⟨_, how, has, live⟩ := ready
    exact .inr (next_entry width how has (path.depth small) (live.depth small) live past)

theorem prev (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (small : h ≤ 128) (path : AtGap w.cfg w.store h t x l r)
    (past : List Page) :
    (l = [] ∧ CursorResult w .backward t.root x [] past absent x) ∨
    ∃ e pre z g, l = pre ++ [e] ∧ AtGap w.cfg w.store h t z pre (e :: r) ∧
      Backed w g e ∧ CursorResult w .backward t.root x [] past (present g.data) z := by
  cases settle ord route path .back with
  | inl stop =>
    exact .inl ⟨stop.1, end_of_tree width stop.2 (path.depth small) t.root past⟩
  | inr ready =>
    let ⟨_, how, has, live⟩ := ready
    exact .inr (prev_entry width how has (path.depth small) (live.depth small) live past)

end Scan
