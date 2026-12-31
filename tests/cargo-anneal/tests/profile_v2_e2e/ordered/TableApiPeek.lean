-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanAdvance

namespace Scan
open Spec

variable {w : World} {h : Nat} {t : View} {x : Focus} {l r : List Entry}

def peek : Side → Method
  | .front => .peekNext
  | .back => .peekPrev

private theorem peekEnd {d : Side} (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (how : Settle w d x x false) (depth : x.path.length ≤ 128)
    (root : Page) (past : List Page) :
    CursorResult w (peek d) root x [] past absent x := by
  cases ensure width how depth depth root past with
  | inl ok =>
    let ⟨done, proof⟩ := ok
    cases d <;> exact .inl ⟨done, .call proof rfl (.done rfl)⟩
  | inr fail =>
    let ⟨done, q, path, bad, proof⟩ := fail
    cases d <;> exact .inr ⟨done, q, path, bad, .call proof rfl (.done rfl)⟩

-- Settling can change the saved path, but neither peek crosses a row.
theorem peekNext (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (small : h ≤ 128) (path : AtGap w.cfg w.store h t x l r)
    (past : List Page) :
    (r = [] ∧ CursorResult w .peekNext t.root x [] past absent x) ∨
    ∃ e tail y g, r = e :: tail ∧ AtGap w.cfg w.store h t y l r ∧
      Backed w g e ∧ CursorResult w .peekNext t.root x [] past (present g.data) y := by
  cases settle ord route path .front with
  | inl stop => exact .inl ⟨stop.1, peekEnd width stop.2 (path.depth small) t.root past⟩
  | inr ready =>
    let ⟨y, how, has, live⟩ := ready
    let ⟨e, tail, eq, row, _⟩ := live.next has
    let ⟨g, backed, entry⟩ := get_entry width row y.tip.pos
    refine .inr ⟨e, tail, y, g, eq, live, backed, ?_⟩
    cases ensure width how (path.depth small) (live.depth small) t.root past with
    | inl ok =>
      let ⟨done, proof⟩ := ok
      exact .inl ⟨done, .call proof rfl (.call (entry (.live done)) rfl (.done rfl))⟩
    | inr fail =>
      let ⟨done, q, path, bad, proof⟩ := fail
      exact .inr ⟨done, q, path, bad, .call proof rfl (.done rfl)⟩

theorem peekPrev (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (small : h ≤ 128) (path : AtGap w.cfg w.store h t x l r)
    (past : List Page) :
    (l = [] ∧ CursorResult w .peekPrev t.root x [] past absent x) ∨
    ∃ e pre y g, l = pre ++ [e] ∧ AtGap w.cfg w.store h t y l r ∧
      Backed w g e ∧ CursorResult w .peekPrev t.root x [] past (present g.data) y := by
  cases settle ord route path .back with
  | inl stop => exact .inl ⟨stop.1, peekEnd width stop.2 (path.depth small) t.root past⟩
  | inr ready =>
    let ⟨y, how, has, live⟩ := ready
    let ⟨e, pre, eq, row, _⟩ := live.prev has
    let ⟨g, backed, entry⟩ := get_entry width row y.tip.pos
    refine .inr ⟨e, pre, y, g, eq, live, backed, ?_⟩
    cases ensure width how (path.depth small) (live.depth small) t.root past with
    | inl ok =>
      let ⟨done, proof⟩ := ok
      exact .inl ⟨done, .call proof rfl (.check (Nat.not_lt_of_ge has)
        (.call (entry (.live done)) rfl (.done rfl)))⟩
    | inr fail =>
      let ⟨done, q, path, bad, proof⟩ := fail
      exact .inr ⟨done, q, path, bad, .call proof rfl (.done rfl)⟩

end Scan
