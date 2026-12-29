-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanAdvance
import ScanCompare

namespace Scan
open Spec Trusted.MirSemantics

variable {w : World} {log : History} {x y : Focus} {p : Page}
variable {l r m n : List Entry} {t : View} {h : Nat}

private def zipped (w : World) (log : History) (left right : List Frame)
    (o : OrderingVal) :=
  Run w ⟨.compare, [], .ordering o, [], log⟩ 17
    (pack [(49, .zip left right)]) log

private theorem zip_less {left right : List Frame} (lt : PathLess left right) :
    zipped w log left right .less := by
  induction lt with
  | first h => exact .compare (.lt h) (.done rfl)
  | later f _ ih => exact .compare (.eq rfl) (.jump ih)

private theorem zip_greater {left right : List Frame} (lt : PathLess right left) :
    zipped w log left right .greater := by
  induction lt with
  | first h => exact .compare (.gt h) (.done rfl)
  | later f _ ih => exact .compare (.eq rfl) (.jump ih)

def CompareTrace (w : World) (log : History) (p : Page) (x y : Focus)
    (o : OrderingVal) :=
  Trace w .compare [.shared (cursor p x), .shared (cursor p y)] log log (.ordering o) []

private theorem separate_pages {o : OrderingVal}
    (ne : x.tip.page ≠ y.tip.page) (len : x.path.length = y.path.length)
    (zip : zipped w log x.path y.path o) : CompareTrace w log p x y o :=
  .call (number p x) rfl (.call (number p y) rfl (.no ne
    (.yes len (.jump zip))))

private theorem one_page (eq : x.tip.page = y.tip.page) :
    ∃ o, CompareTrace w log p x y o ∧ (isLt o = true ↔ x.tip.pos < y.tip.pos) := by
  cases Nat.lt_trichotomy x.tip.pos y.tip.pos with
  | inl lt =>
    refine ⟨.less, ?_, ⟨fun _ => lt, fun _ => rfl⟩⟩
    exact .call (number p x) rfl (.call (number p y) rfl (.yes eq
      (.call (cursor_position p x) rfl (.call (cursor_position p y) rfl
        (.compare (.lt lt) (.done rfl))))))
  | inr ge =>
    cases ge with
    | inl same =>
      refine ⟨.equal, ?_, ⟨fun h => (by cases h), fun lt => False.elim
        (Nat.not_lt_of_ge (Nat.le_of_eq same.symm) lt)⟩⟩
      exact .call (number p x) rfl (.call (number p y) rfl (.yes eq
        (.call (cursor_position p x) rfl (.call (cursor_position p y) rfl
          (.compare (.eq same) (.done rfl))))))
    | inr gt =>
      refine ⟨.greater, ?_, ⟨fun h => (by cases h), fun lt => False.elim
        (Nat.not_lt_of_ge (Nat.le_of_lt gt) lt)⟩⟩
      exact .call (number p x) rfl (.call (number p y) rfl (.yes eq
        (.call (cursor_position p x) rfl (.call (cursor_position p y) rfl
          (.compare (.gt gt) (.done rfl))))))

-- Redb normalizes just the front cursor. The back may still denote the
-- gap at the end of the preceding leaf. In that case comparison can give
-- Greater for equal ranks, but it must never give Less.
theorem compare_position (left : AtGap w.cfg w.store h t x l r)
    (right : AtGap w.cfg w.store h t y m n)
    (normal : Has .front x.tip ∨ r = []) (log : History) :
    ∃ o, CompareTrace w log t.root x y o ∧ (isLt o = true ↔ l.length < m.length) := by
  have len := left.length.trans right.length.symm
  cases compare_gaps left right with
  | inl hit =>
    let ⟨o, proof, lt⟩ := one_page (w := w) (log := log) (p := t.root) hit.1
    exact ⟨o, proof, lt.trans hit.2⟩
  | inr diff =>
    cases diff with
    | inl ahead =>
      let ⟨ne, path, unread, _, lt⟩ := ahead
      have less := lt (normal.elim id (fun eq => False.elim (unread eq)))
      exact ⟨.less, separate_pages ne len (zip_less path), fun _ => less, fun _ => rfl⟩
    | inr ahead =>
      let ⟨ne, path, _, le, _⟩ := ahead
      exact ⟨.greater, separate_pages (Ne.symm ne) len (zip_greater path),
        fun h => (by cases h), fun lt => False.elim (Nat.not_lt_of_ge le lt)⟩

end Scan
