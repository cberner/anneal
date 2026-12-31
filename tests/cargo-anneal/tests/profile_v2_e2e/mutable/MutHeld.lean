-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutDetached
import MutGives
import MutPeekRun
import MutService

namespace MutCursor
open Spec
open Scan (Data ok absent present)

variable {a : Profile} {i : Image} {h : Home} {desc : Bool} {xs : List Entry}
  {d : Side} {z : Storage a} {l r : List Entry} {pos : Data} {x : Scan.Focus}

-- Only peeks on an open run can reach these cases. Even a detached
-- read failure returns the original inner state to the public wrapper.
def Held (z : Storage a) (i : Image) (h : Home) (desc : Bool)
    (xs : List Entry) (d : Side) :=
  let s := h.live desc xs
  let t := h.cursor i desc xs
  (∃ out log, RunPeek z i h xs desc d out log ∧
    Gives a i (neighbor d s.before s.after) out ∧
    Inner (inspect d) t [] (ok out) t (readEnd s d :: log)) ∨
  ∃ why log, PeekFault z i s.before s.after t d why t log .buffered ∧
    Inner (inspect d) t [] why.result t log

private theorem predecessor (path : At a i pos l r)
    (same : position x = pos) (has : 0 < x.tip.pos) :
    ∃ e g, l.getLast? = some e ∧ Reads a i x (x.tip.pos - 1) g e := by
  cases path with
  | empty => cases same
  | @live db height t _ _ _ old =>
    cases position_inj same
    obtain ⟨e, pre, rfl, row, _⟩ := old.prev has
    obtain ⟨g, read⟩ := lookup_guard (a := a) (i := ⟨db, height, some t⟩)
      (x := x) row x rfl rfl
    exact ⟨e, g, by rw [List.getLast?_append]; rfl, read⟩

theorem Anchored.previous (anchor : Anchored a i h) (xs : List Entry)
    (z : Storage a) : Held z i h true xs .left := by
  have leaf := anchor.leaf
  unfold Local at leaf
  cases eq : h.focus with
  | none =>
    rw [eq] at leaf
    rw [leaf.2]
    exact .inl ⟨_, [], .endPair _ _, .empty, peek_saved .empty _ _ _⟩
  | some x =>
    have pos : position x = h.pos := by rw [Home.pos, eq]
    by_cases has : 0 < x.tip.pos
    · obtain ⟨e, g, last, read⟩ := predecessor anchor.gap pos has
      have gives : Gives a i h.front.getLast? (present (guards g)) := by
        rw [last]
        exact .page read.1 read.2.1
      have ran := peek_saved (.row has g) i.root h xs
      rw [pos] at ran
      exact .inl ⟨_, _, .localRow eq has last read, gives, ran⟩
    · rw [eq] at leaf
      have left := List.eq_nil_of_length_eq_zero
        (leaf.2.2.1.symm.trans (Nat.eq_zero_of_not_pos has))
      have start : h.front = [] := by rw [Home.front, anchor.first left, left]; rfl
      have gives : Gives a i h.front.getLast? absent := by rw [start]; exact .empty
      have ran := peek_saved (.first has) i.root h xs
      rw [pos] at ran
      exact .inl ⟨_, [], .endPair _ _, gives, ran⟩

theorem Window.successor (w : Window a i h false xs) (z : Storage a) :
    Held z i h false xs .right := by
  cases eq : h.back with
  | nil =>
    have gives : Gives a i h.back.head? absent := by rw [eq]; exact .empty
    refine .inl ⟨_, [], .endPair _ _, gives, peek_successor ?_⟩
    rw [eq]
    exact .empty _
  | cons e tail =>
    have rows := w.anchored.gap.rows
    rw [eq] at rows
    obtain ⟨t, view, step⟩ := reread w.valid rows z.access
    have header : i.root = MutCursor.header t.root t.rows.length := by
      rw [Image.root, view]
    have head : h.back.head? = some e := by rw [eq]; rfl
    cases step with
    | inl hit =>
      obtain ⟨g, log, read⟩ := hit
      refine .inl ⟨_, _, .detached view head read, ?_, peek_successor ?_⟩
      · change Gives a i h.back.head? _
        rw [head]
        cases read with
        | found _ _ _ row => exact .page row (guard_reads row)
      · rw [header, head]
        cases read
        exact .row _ _ _ _ _ _
    | inr fault =>
      obtain ⟨log, fail⟩ := fault
      refine .inr ⟨_, _, .detached (ends _) view head fail, peek_successor ?_⟩
      rw [header, head]
      cases fail
      · exact .seek _ _ _ _ _
      · exact .next _ _ _ _ _ _

theorem Window.held (w : Window a i h desc xs) (has : xs ≠ []) (d : Side)
    (z : Storage a) : Held z i h desc xs d := by
  cases desc <;> cases d
  · exact w.successor z
  · let e := xs.getLast has
    have last : xs.getLast? = some e := List.getLast?_eq_some_getLast has
    have hit : buffered (h.live false xs) .left = some e := by
      change (h.left ++ xs).getLast? = _
      rw [List.getLast?_append, last]
      rfl
    have nearest : (h.live false xs).before.getLast? = some e := by
      change (h.earlier ++ (h.left ++ xs)).getLast? = _
      rw [List.getLast?_append, List.getLast?_append, last]
      rfl
    refine .inl ⟨_, [], .endPair _ _, ?_, ?_⟩
    · rw [neighbor, nearest, hit]
      exact w.gives has (List.getLast_mem has)
    · rw [hit]
      exact peek_copy hit _ _
  · cases xs with
    | nil => exact False.elim (has rfl)
    | cons e rest =>
      exact .inl ⟨_, [], .endPair _ _, w.gives has (.head _),
        peek_copy (e := e) (d := .right) (s := h.live true (e :: rest)) rfl _ _⟩
  · exact w.anchored.previous xs z

end MutCursor
