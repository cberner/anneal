-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanSwing

namespace Scan
open Spec

variable {w : World} {d : Side} {x y : Focus} {ready : Bool}
variable {h : Nat} {t : View} {l r : List Entry}

inductive Settle (w : World) (d : Side) (x : Focus) : Focus → Bool → Prop where
  | stay (has : Has d x.tip) : Settle w d x x true
  | endTree (no : ¬Has d x.tip) (up : Swing w d x.path none) :
      Settle w d x x false
  | cross {y : Focus} (no : ¬Has d x.tip) (move : Move w d x (some y))
      (has : Has d y.tip) : Settle w d x y true

theorem settle (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (path : AtGap w.cfg w.store h t x l r) (d : Side) :
    (Spent d l r ∧ Settle w d x x false) ∨
      ∃ y, Settle w d x y true ∧ Has d y.tip ∧ AtGap w.cfg w.store h t y l r := by
  have split : Has d x.tip ∨ ¬Has d x.tip := by
    cases d <;> unfold Has <;> dsimp only <;> exact Decidable.em _
  cases split with
  | inl yes => exact .inr ⟨x, .stay yes, yes, path⟩
  | inr no =>
    cases crossing ord route path no with
    | inl endTree => exact .inl ⟨endTree.1, .endTree no endTree.2⟩
    | inr moved =>
      let ⟨y, move, yes, next⟩ := moved
      exact .inr ⟨y, .cross no move yes, yes, next⟩

private def registers (d : Side) (x : Focus) :=
  pack [(1, .alias ⟨1001, []⟩), (2, .alias ⟨1002, []⟩), (3, side d),
    (4, .alias ⟨1004, []⟩), (1001, present (leafValue x.tip)),
    (1002, .frames x.path), (1004, fetcher)]

private def prepared (w : World) (d : Side) (x : Focus) (past : List Page)
    (after : History) (out : Data) (tip : Tip) (path : List Frame) :=
  Run w ⟨.prepareLeaf, [1001, 1002, 1004], out,
    [present (leafValue tip), .frames path, fetcher], after⟩
    1 (registers d x) (.live past)

private theorem same_leaf (past : List Page) (has : Has d x.tip) :
    prepared w d x past (.live past) (ok (.bits 1)) x.tip x.path := by
  cases d with
  | front => exact .call (is_next .front) rfl (.yes has (.done rfl))
  | back =>
    exact .call (is_next .back) rfl (.call (is_next .back) rfl
      (.yes has (.done rfl)))

-- Both tests go through the actual direction helper. On a crossing,
-- prepare_leaf loops once with the newly installed leaf.
private theorem need_move {past : List Page} {after : History}
    {out : Data} {tip : Tip} {path : List Frame} (no : ¬Has d x.tip)
    (rest : Run w ⟨.prepareLeaf, [1001, 1002, 1004], out,
        [present (leafValue tip), .frames path, fetcher], after⟩
      16 (registers d x) (.live past)) :
    prepared w d x past after out tip path := by
  cases d with
  | front =>
    exact .call (is_next .front) rfl (.no no
      (.call (is_next .front) rfl
        (.jump rest)))
  | back =>
    exact .call (is_next .back) rfl (.call (is_next .back) rfl
      (.no no (.jump rest)))

def prepareArgs (d : Side) (x : Focus) :=
  [Data.mutable (present (leafValue x.tip)), .mutable (.frames x.path),
    side d, .mutable fetcher]

theorem prepare_leaf (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (how : Settle w d x y ready)
    (depth : x.path.length ≤ 128) (depth' : y.path.length ≤ 128)
    (past : List Page) :
    (∃ done, Trace w .prepareLeaf (prepareArgs d x) (.live past) (.live done)
      (ok (flag ready)) [present (leafValue y.tip), .frames y.path, fetcher]) ∨
    ∃ done q path, w.allow done q = false ∧
      Trace w .prepareLeaf (prepareArgs d x) (.live past) (.failed done q)
        (err (.failure q)) [present (leafValue x.tip), .frames path, fetcher] := by
  cases how with
  | stay has =>
    exact .inl ⟨past, .jump
      (same_leaf past has)⟩
  | endTree no up =>
    exact .inl ⟨past, .jump (need_move no (.call (move_end up depth past) rfl (.done rfl)))⟩
  | cross no move has =>
    cases move_leaf width move depth depth' past with
    | inl ok =>
      let ⟨done, proof⟩ := ok
      exact .inl ⟨done, .jump (need_move no (.call proof rfl (.jump
          (same_leaf done has))))⟩
    | inr fail =>
      let ⟨done, q, path, failed, proof⟩ := fail
      exact .inr ⟨done, q, path, failed, .jump
        (need_move no (.call proof rfl (.done rfl)))⟩

end Scan
