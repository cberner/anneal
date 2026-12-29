-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanPrepareLeaf

namespace Scan
open Spec

variable {w : World} {d : Side} {x y : Focus} {ready : Bool}

def CursorResult (w : World) (m : Method) (root : Page) (x : Focus)
    (args : List Data) (past : List Page) (value : Data) (y : Focus) :=
  let inputs := Data.mutable (cursor root x) :: args
  (∃ done, Trace w m inputs (.live past) (.live done)
    (ok value) [cursor root y]) ∨
  ∃ done q path, w.allow done q = false ∧
    Trace w m inputs (.live past) (.failed done q) (err (.failure q))
      [cursorValue root path (present (leafValue x.tip)) true]

theorem ensure (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (how : Settle w d x y ready)
    (depth : x.path.length ≤ 128) (depth' : y.path.length ≤ 128)
    (root : Page) (past : List Page) :
    CursorResult w .ensure root x [side d] past (flag ready) y := by
  cases prepare_leaf width how depth depth' past with
  | inl ok =>
    let ⟨done, proof⟩ := ok
    exact .inl ⟨done, .call (check_cursor root x) rfl
      (.call proof rfl (.call
        (latch_ok (cursor root y) (flag ready)) rfl (.done rfl)))⟩
  | inr fail =>
    let ⟨done, q, path, no, proof⟩ := fail
    exact .inr ⟨done, q, path, no, .call (check_cursor root x) rfl
      (.call proof rfl (.call
        (latch_failure root q path (present (leafValue x.tip))) rfl (.done rfl)))⟩

theorem in_leaf (w : World) (log : History) (tip : Tip) :
    Trace w .inLeaf [.closure .inLeaf [], .shared (leafValue tip)] log log
      (.test (tip.pos ≠ tip.len)) [] :=
  .done rfl

theorem normalize (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (how : Settle w .front x y ready)
    (depth : x.path.length ≤ 128) (depth' : y.path.length ≤ 128)
    (le : x.tip.pos ≤ x.tip.len) (root : Page) (past : List Page) :
    CursorResult w .normalize root x [] past unit y := by
  have test := in_leaf w (.live past) x.tip
  have atEnd : ¬Has .front x.tip → ¬x.tip.pos ≠ x.tip.len :=
    fun no ne => no (Nat.lt_of_le_of_ne le ne)
  cases how with
  | stay has =>
    exact .inl ⟨past, .call (check_cursor root x) rfl (.call test rfl
      (.yes (Nat.ne_of_lt has) (.done rfl)))⟩
  | endTree no up =>
    exact .inl ⟨past, .call (check_cursor root x) rfl (.call test rfl
      (.no (atEnd no) (.call (move_end up depth past) rfl
        (.call (latch_ok (cursor root x) absent) rfl (.done rfl)))))⟩
  | @cross y no move has =>
    cases move_leaf width move depth depth' past with
    | inl ok =>
      let ⟨done, proof⟩ := ok
      let temp := cursorValue root y.path (present (leafValue x.tip)) false
      exact .inl ⟨done, .call (check_cursor root x) rfl (.call test rfl
        (.no (atEnd no) (.call proof rfl
          (.call (latch_ok temp (present (leafValue y.tip))) rfl (.done rfl)))))⟩
    | inr fail =>
      let ⟨done, q, path, bad, proof⟩ := fail
      exact .inr ⟨done, q, path, bad, .call (check_cursor root x) rfl
        (.call test rfl (.no (atEnd no) (.call proof rfl
          (.call (latch_failure root q path (present (leafValue x.tip)))
            rfl (.done rfl)))))⟩

end Scan
