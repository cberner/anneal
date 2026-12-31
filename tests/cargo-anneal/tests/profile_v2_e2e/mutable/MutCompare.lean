-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutBytes

namespace MutCursor
open Spec

variable {a : Profile} {i : Image} {h : Home} {desc : Bool} {xs : List Entry}
  {e : Entry}

theorem Window.pending (w : Window a i h desc xs) (has : xs ≠ []) :
    Pending a i h desc xs := ⟨w.valid, w.anchored, has, w.sorted⟩

theorem Window.refused (w : Window a i h desc xs) :
    Ready a i (afterRefusal i h desc xs) (h.live desc xs).before (h.live desc xs).after := by
  cases xs with
  | cons => exact .waiting w (List.cons_ne_nil _ _)
  | nil =>
    have before : (h.live desc []).before = h.front := by
      cases desc <;> simp [InsertRun.State.before, Home.front, Home.live]
    have after : (h.live desc []).after = h.back := by cases desc <;> rfl
    rw [before, after]
    exact .resting w.valid w.anchored.gap

theorem Home.pushed (h : Home) (desc : Bool) (xs : List Entry) (e : Entry) :
    h.live desc (extendRun desc xs e) = (h.live desc xs).push e := rfl

theorem additional (s : InsertRun.State) (e : Entry) :
    size (s.push e).buffer = size s.buffer + (e.1.length + e.2.length) := by
  rcases s with ⟨_ | _, earlier, left, xs, right⟩
  · change size (left ++ (xs ++ [e])) = size (left ++ xs) + _
    rw [← List.append_assoc, size_append (left ++ xs) [e], size, size, Nat.add_zero]
  · change size (e :: xs) = size xs + _
    rw [size, Nat.add_comm (size xs)]

theorem Window.added (w : Window a i h desc xs) (typed : Typed a e)
    (edit : InsertRun.Inserted a.cfg (h.live desc xs) e) : Added a i h desc xs e := by
  unfold Added
  intro s next t
  have n : next.length = xs.length + 1 := by
    unfold next extendRun
    cases desc <;> simp
  have has : next ≠ [] := by
    intro empty
    rw [empty, List.length_nil] at n
    exact Nat.succ_ne_zero _ n.symm
  have p : Pending a i h desc next := ⟨w.valid, w.anchored, has, edit.2.2.2.1⟩
  refine ⟨edit, rfl, p, n, n.symm ▸ w.increment, additional s e, ?_⟩
  intro small
  refine ⟨w.valid, w.anchored, p.sorted, ?_, .inr small⟩
  intro x mem
  change x ∈ (s.push e).rows at mem
  rw [edit.2.2.1] at mem
  cases List.mem_append.mp mem with
  | inl yes => exact w.encoded x (List.mem_append_left _ yes)
  | inr yes =>
    cases yes with
    | head => exact typed
    | tail _ later => exact w.encoded x (List.mem_append_right _ later)

theorem Window.decideKey (w : Window a i h desc xs) (typed : Typed a e) :
    ∃ b, Decision a (h.live desc xs) e.1 b ∧ (b = false → Added a i h desc xs e) := by
  have check := fun tb => InsertRun.law.checks tb a.fixed a.cfg a.order _ w.sorted
    (fun x mem => (w.encoded x mem).1) e.1 typed.1
  obtain ⟨b, value, iff, duplicate, effect⟩ := check true
  refine ⟨b, ⟨?_, iff, duplicate⟩, fun ok => w.added typed (effect ok e.2)⟩
  intro tb
  obtain ⟨u, run, same, _⟩ := check tb
  have eq : u = b := by
    have agree := same.trans iff.symm
    cases u <;> cases b
    · rfl
    · cases agree.mp rfl
    · cases agree.mpr rfl
    · rfl
  rw [← eq]
  exact run

end MutCursor
