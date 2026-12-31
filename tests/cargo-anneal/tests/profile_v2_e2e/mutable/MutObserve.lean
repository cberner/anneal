-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutBrowse
import MutPrepare
import GuardRead

namespace MutCursor
open Spec
open Scan (Data ok absent flag present)

variable {a : Profile} {i : Image} {pos : Data} {l r : List Entry} {d : Side}

theorem guard_reads {g : Scan.Guard} {e : Entry}
    (back : Scan.Backed (a.world i.db reliable) g e) : Delivers a i g e := by
  obtain ⟨page, rows, j, stored, fields, _, same, key, value⟩ := back
  have k : Point.typed a.fixed e.1 := by
    rw [same] at key
    exact Scan.Read.sized a.types.1 key
  have v : Point.typed a.fixed e.2 := by
    rw [same] at value
    exact Scan.Read.sized a.types.2 value
  let source : Point.Snapshot := ⟨g.page, page⟩
  exact ⟨page, stored, Point.delivers source key fields.header.length k,
    Point.delivers source value fields.header.length v⟩

theorem lookup_guard {x : Scan.Focus} {n e}
    (row : Scan.ReadsRow a.cfg i.db x.tip n e) (y : Scan.Focus)
    (page : y.tip.page = x.tip.page) (size : y.tip.len = x.tip.len) :
    ∃ g, Reads a i y n g e := by
  let w := a.world i.db reliable
  obtain ⟨g, back, raw⟩ := Scan.get_entry (w := w) row y.tip.pos
  refine ⟨g, back, guard_reads back, ?_⟩
  have eq : y.tip = ⟨x.tip.page, y.tip.pos, x.tip.len⟩ := by
    rw [← page, ← size]
  rw [eq]
  exact raw _

theorem consume {x : Scan.Focus} {t : View}
    (path : Scan.AtGap a.cfg i.db i.height t x l r) (has : d.has x) :
    ∃ e u v, Take d l r e u v ∧ Scan.ReadsRow a.cfg i.db x.tip (d.slot x) e ∧
      Scan.AtGap a.cfg i.db i.height t (d.shift x) u v := by
  cases d
  · obtain ⟨e, tail, rfl, row, more⟩ := path.next has
    exact ⟨e, _, tail, .next, row, more⟩
  · obtain ⟨e, pre, rfl, row, more⟩ := path.prev has
    exact ⟨e, pre, _, .prev, row, more⟩

theorem row_seen {allow x log} {t : View} (view : i.view = some t)
    (path : Scan.AtGap a.cfg i.db i.height t x l r) (has : d.has x)
    (ready : Visit a i allow d pos (position x) (ok (flag true)) log)
    (moving : Bool) : Found a i moving d pos l r allow := by
  obtain ⟨e, u, v, take, row, advanced⟩ := consume (a := a) (i := i) path has
  obtain ⟨g, reads⟩ := lookup_guard (a := a) (i := i) (x := x) row
    (useLeaf moving d x) (by cases moving <;> rfl) (by cases moving <;> rfl)
  have seen := Seen.row ready has path.bounds.2.2 take reads
  refine ⟨_, _, _, _, _, seen, ?_, seen.publicRead⟩
  cases i
  cases view
  cases moving
  · exact .live path
  · exact .live advanced

theorem observe {allow moving e} (valid : Valid a i) (path : At a i pos l r) :
    Found a i moving d pos l r allow ∨
    ∃ next log, Visit a i allow d pos next (Error.result e) log ∧
      Public (browse moving d) (clean i.root pos) [] e.result (clean i.root next) true log := by
  rcases prepare valid path allow d e with stop | found | failed
  · obtain ⟨spent, log, checked⟩ := stop
    have seen := Seen.endTree (moving := moving) spent checked
    exact .inl ⟨_, _, _, _, _, seen, path, seen.publicRead⟩
  · obtain ⟨t, x, log, view, next, has, visit⟩ := found
    exact .inl (row_seen view next has visit moving)
  · obtain ⟨_, _, visit⟩ := failed
    exact .inr ⟨_, _, visit, visit.publicError moving⟩

theorem browsing : Browsing := by
  refine ⟨?_, fun _ _ valid _ _ _ path _ _ _ _ => observe valid path⟩
  intro a i valid pos l r path moving d
  cases observe (e := prior) (allow := reliable) (d := d) (moving := moving) valid path with
  | inl ok => exact ok
  | inr fail =>
    obtain ⟨_, _, impossible, _⟩ := fail
    exact False.elim impossible.unreliable

end MutCursor
