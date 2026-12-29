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

variable {c : Config} {s : Store} {h : Nat} {t : View} {x : Focus}
variable {l r : List Entry}

def atPos (x : Focus) (i : Nat) : Focus :=
  ⟨x.path, ⟨x.tip.page, i, x.tip.len⟩⟩

-- The index used for entry_ranges points at the row consumed at this
-- step. The byte image belongs to the very same leaf in the saved path.
def ReadsRow (c : Config) (s : Store) (tip : Tip) (i : Nat) (e : Entry) : Prop :=
  ∃ page xs, s tip.page = some page ∧ Fields.LeafFields c page xs ∧
    tip.len = xs.length ∧ xs[i]? = some e

theorem AtGap.next (path : AtGap c s h t x l r) (has : Has .front x.tip) :
    ∃ e tail, r = e :: tail ∧ ReadsRow c s x.tip x.tip.pos e ∧
      AtGap c s h t (atPos x (x.tip.pos + 1)) (l ++ [e]) tail := by
  induction path with
  | @here t l r data rows =>
    have ne := AtGap.unread (.here data rows) has
    let ⟨e, tail, eq⟩ := List.exists_cons_of_ne_nil ne
    subst r
    let ⟨page, load, fields⟩ := Fields.leaf_fields data
    refine ⟨e, tail, rfl, ⟨page, t.rows, load, fields, rfl, ?_⟩, ?_⟩
    · change t.rows[l.length]? = some e
      rw [rows]
      exact at_child l tail e
    · have same : t.rows = (l ++ [e]) ++ tail := by
        rw [List.append_assoc]; exact rows
      have move := AtGap.here data same
      rw [List.length_append] at move
      exact move
  | @via h t a u b ks x l r level _ ih =>
    let ⟨e, tail, eq, item, right⟩ := ih has
    refine ⟨e, tail ++ contents b, ?_, item, ?_⟩
    · rw [eq]; rfl
    · rw [List.append_assoc]
      exact .via level right

theorem AtGap.prev (path : AtGap c s h t x l r) (has : Has .back x.tip) :
    ∃ e pre, l = pre ++ [e] ∧ ReadsRow c s x.tip (x.tip.pos - 1) e ∧
      AtGap c s h t (atPos x (x.tip.pos - 1)) pre (e :: r) := by
  induction path with
  | @here t l r data rows =>
    let ⟨pre, e, eq⟩ := exists_last (xs := l) (List.length_pos_iff.mp has)
    subst l
    let ⟨page, load, fields⟩ := Fields.leaf_fields data
    have pos : (pre ++ [e]).length - 1 = pre.length := by
      rw [List.length_append]; rfl
    refine ⟨e, pre, rfl, ⟨page, t.rows, load, fields, rfl, ?_⟩, ?_⟩
    · change t.rows[(pre ++ [e]).length - 1]? = some e
      rw [rows, pos, List.append_assoc]
      exact at_child pre r e
    · simp only [atPos, pos]
      rw [List.append_assoc] at rows
      exact .here data rows
  | @via h t a u b ks x l r level _ ih =>
    let ⟨e, pre, eq, item, left⟩ := ih has
    refine ⟨e, contents a ++ pre, ?_, item, ?_⟩
    · rw [eq, List.append_assoc]
    · exact .via level left

end Scan
