-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutNeighborSpec
import MutObserve

namespace MutCursor
open Spec
open Scan (Data ok absent present flag)

variable {a : Profile} {i : Image} {pos : Data} {l r : List Entry}

-- Decompose a global split at the focus. Lifting one level extends
-- only the outer two lists. No sibling or separator is inserted into
-- the leaf range supplied to extend_from_leaf_range.
theorem local_rows {c db height t x} (path : Scan.AtGap c db height t x l r) :
    ∃ page earlier left right later, db x.tip.page = some page ∧
      Fields.LeafFields c page (left ++ right) ∧ x.tip.pos = left.length ∧
      x.tip.len = (left ++ right).length ∧ l = earlier ++ left ∧ r = right ++ later := by
  induction path with
  | @here t l r data rows =>
    obtain ⟨page, read, fields⟩ := Fields.leaf_fields data
    rw [rows] at fields
    refine ⟨page, [], l, r, [], read, fields, rfl, ?_, rfl, (List.append_nil _).symm⟩
    exact congrArg List.length rows
  | @via h t before child after ks x u v level part ih =>
    obtain ⟨page, pre, left, right, post, read, fields, eq, len, rfl, rfl⟩ := ih
    exact ⟨page, contents before ++ pre, left, right, post ++ contents after,
      read, fields, eq, len, (List.append_assoc _ _ _).symm, List.append_assoc _ _ _⟩

theorem anchor (path : At a i pos l r)
    (first : ∀ x, pos = position x → x.tip.pos = 0 → l = []) :
    ∃ h, Anchored a i h ∧ h.pos = pos ∧ h.front = l ∧ h.back = r := by
  cases path with
  | empty => exact ⟨vacantHome, ⟨.empty, ⟨rfl, rfl⟩, fun _ => rfl⟩, rfl, rfl, rfl⟩
  | @live db height t x l r path =>
    obtain ⟨page, pre, left, right, post, read, fields, eq, len, rfl, rfl⟩ :=
      local_rows path
    refine ⟨⟨some x, page, pre, left, right, post⟩,
      ⟨.live path, ⟨read, fields, eq, len⟩, ?_⟩, rfl, rfl, rfl⟩
    intro empty
    change left = [] at empty
    have gone := first x rfl (by rw [eq, empty]; rfl)
    rw [empty, List.append_nil] at gone
    exact gone

theorem position_inj {x y} (eq : position x = position y) : x = y := by
  rcases x with ⟨p, q, i, n⟩
  rcases y with ⟨r, s, j, m⟩
  simp [position, Scan.present, Scan.leafValue] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  rfl

theorem Sample.recover {allow start log}
    (sample : Sample a i allow .left start l r pos log)
    (path : At a i pos l r) :
    ∃ h, Anchored a i h ∧ h.pos = pos ∧ h.front = l ∧ h.back = r := by
  apply anchor path
  intro x eq zero
  cases sample with
  | endTree stop => exact stop
  | @row y e g log _ has =>
    cases position_inj eq
    exact False.elim (Nat.ne_of_lt has zero.symm)

theorem sample {allow d e} (valid : Valid a i) (path : At a i pos l r) :
    (∃ next log, Sample a i allow d pos l r next log ∧ At a i next l r) ∨
    ∃ next log, Visit a i allow d pos next (Error.result e) log := by
  rcases prepare valid path allow d e with stop | yes | fail
  · obtain ⟨spent, log, visit⟩ := stop
    exact .inl ⟨_, _, .endTree spent visit, path⟩
  · obtain ⟨t, x, log, view, here, has, visit⟩ := yes
    obtain ⟨row, _, _, take, slot, _⟩ := consume (a := a) (i := i) here has
    have edge : neighbor d l r = some row := by
      cases take
      · rfl
      · rw [neighbor, List.getLast?_append]
        rfl
    obtain ⟨g, reads⟩ := lookup_guard (a := a) (i := i) (x := x) slot x rfl rfl
    refine .inl ⟨_, _, .row visit has here.bounds.2.2 edge reads, ?_⟩
    cases i
    cases view
    exact .live here
  · exact .inr fail

end MutCursor
