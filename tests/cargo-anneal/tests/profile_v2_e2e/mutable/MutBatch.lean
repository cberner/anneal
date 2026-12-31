-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutSaved
import MutCommit
import MutHome

namespace MutCursor
open Spec TreeFlow SpliceRun TreeEdit.Flush

variable {a : Profile} {i : Image} {h : Home} {desc : Bool} {xs : List Entry}
variable {d : PageLog.Directory} {b : Batch}

theorem Anchored.original (slot : Anchored a i h) (xs : List Entry) :
    (h.gap xs).original = i.rows := by
  rw [slot.gap.rows]
  simp only [Home.gap, Gap.original, Home.front, Home.back, List.append_assoc]

theorem Home.rows (h : Home) (desc : Bool) (xs : List Entry) :
    (h.live desc xs).rows = h.front ++ xs ++ h.back := by
  cases desc <;> simp [Home.live, Home.front, InsertRun.State.rows,
    InsertRun.State.before, InsertRun.State.after, List.append_assoc]

theorem Pending.later (p : Pending a i h desc xs) :
    ∀ x, x ∈ xs → ∀ y, y ∈ h.later → a.cfg.lt x.1 y.1 := by
  have asc := p.sorted
  rw [Home.rows] at asc
  intro x inside y outside
  exact MapProof.across asc (List.mem_append_right _ inside)
    (List.mem_append_right _ outside)

theorem At.focus {x : Scan.Focus} {t : View} {pos l r}
    (path : At a i pos l r) (eq : position x = pos) (view : i.view = some t) :
    Scan.AtGap a.cfg i.db i.height t x l r := by
  cases path with
  | empty => cases eq
  | live old =>
    cases view
    cases position_inj eq
    exact old

theorem Supply.cursor (p : Pending a i h desc xs) (s : Supply a i h xs b d) :
    Cursor b d i.db (h.gap xs) := by
  refine ⟨p.nonempty, s.add, s.entries, p.anchored.first, ?_, ?_⟩
  · rw [s.config]
    exact p.later
  have leaf := p.anchored.leaf
  have source := s.source
  unfold Local at leaf
  unfold Original at source
  cases focus : h.focus with
  | none =>
    rw [focus] at leaf source
    cases eq : b.source with
    | some => rw [eq] at source; cases source
    | none => rw [leaf.2]; exact ⟨rfl, rfl, rfl, rfl⟩
  | some x =>
    rw [focus] at leaf source
    cases eq : b.source with
    | none => rw [eq] at source; cases source
    | some o =>
      rw [eq] at source
      obtain ⟨t, view, tracked, root, count, page, route, routes⟩ := source
      have path := p.anchored.gap.focus (x := x) (by rw [Home.pos, focus]) view
      have height := path.length.symm
      rw [route, List.length_map, List.length_reverse] at height
      have live : ∀ z, z ∈ o.frames.reverse → Matches a.cfg d i.db z := by
        intro z m
        have mem := List.mem_reverse.mp m
        have fs : b.below = o.frames := by rw [Batch.below, eq]; rfl
        have good := s.input.openPath z (fs.symm ▸ mem)
        exact ⟨good.1.trans s.config, good.2, routes z mem⟩
      obtain ⟨v, tip, rows, saved⟩ := save_path path (d := d) .root route live
        (pre := h.earlier) (post := h.later) (left := h.left) (right := h.right)
        rfl (List.append_nil _) leaf.2.2.1 leaf.2.2.2
      rw [List.reverse_reverse, List.append_nil] at saved
      refine ⟨t, v, ?_, root.symm, count, tip.trans page.symm, rows, ?_⟩
      · rw [← height]
        exact ⟨⟨s.input.supported, s.input.free, s.input.base⟩,
          s.config.symm ▸ (p.valid.live view).1, tracked⟩
      · rw [s.config, ← height]
        exact saved

theorem Pending.install (p : Pending a i h desc xs) (s : Supply a i h xs b d) :
    ∃ j, Spliced a i j h desc xs b d := by
  have ord := a.order
  rw [← s.config] at ord
  obtain ⟨audit, packed, count, size, small, x, crown, installed, verified, protect,
    db, ran, present, free, outside, t, root, rows, tree, _, _, tracked, read⟩ :=
    (TreeCheck.edits ord s.sep).2 b d i.db _ rfl rfl s.input (s.cursor p) s.fits
  let j : Image := ⟨db, height b, some t⟩
  refine ⟨j, s.cursor p, audit, packed, ⟨x, t, crown, installed, rfl, root⟩,
    ⟨verified, protect, db, ran, present, free, outside, rfl⟩, rfl,
    ?_, ?_, rows.trans (InsertRun.Resume.rows desc _), ?_⟩
  · rw [s.config] at tree
    exact ⟨tree, Nat.lt_trans ((congrArg List.length rows).symm ▸ small)
      (show 2 ^ 56 < 2 ^ 64 by decide)⟩
  · rw [s.config, ← root] at read
    exact ⟨tracked, read⟩
  · change t.rows.length = _
    rw [rows, size, s.add, ← count, p.anchored.original]

end MutCursor
