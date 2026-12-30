-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ResumeCut
import ScanLaws
import TreeCheckVerify

namespace InsertRun.Resume
open Spec TreeEdit TreeFlow SpliceRun PageLog

private theorem restore {fixed : Bool} {c : Config} {g : Flush.Gap}
    {db : Store} {h : Nat} {t : View} (ord : KeyOrder c (cmp fixed))
    (tree : WellFormedTree c db h t) (same : t.rows = g.result)
    (asc : ordered c g.result) (has : g.run ≠ [])
    (keys : ∀ x, x ∈ g.run → Grow.Key c x.1) (d tb : Bool) :
    Restores tb fixed c db h t (live d g) := by
  let w : Scan.World :=
    ⟨c, db, cmp fixed, Scan.probes fixed c (cmp fixed), fun _ _ => true⟩
  obtain ⟨q, targetEq, legal, cut⟩ := choose tb d ord asc has keys
  have split := same.trans (rows d g)
  exact ⟨q, targetEq, legal, cut, fun _ _ eq other =>
    other.unique cut (eq.symm.trans split),
    Scan.seek_cut (w := w) ord (Scan.pointRouting fixed ord) tree split cut⟩

theorem law : Law := by
  intro fixed b d db g ord _ sep input gap fits
  obtain ⟨_, _, count, length, _, x, nodes, installed, verified, protect,
    after, ran, present, free, outside, stored⟩ :=
    (TreeCheck.edits ord sep).2 b d db g rfl rfl input gap fits
  refine ⟨x, nodes, installed, verified, protect, after, ran, present, free,
    outside, stored, ?_⟩
  obtain ⟨t, root, same, tree, _, asc, _, read⟩ := stored
  refine ⟨t, root, read, tree, ?_, fun dir => ⟨same.trans (rows dir g), ?_⟩⟩
  · rw [same, length, count, gap.2.1]
  · apply restore ord tree same asc gap.1
    intro e m
    apply input.legal
    rw [gap.2.2.1]
    exact List.mem_append_left _ (List.mem_append_right _ m)

end InsertRun.Resume
