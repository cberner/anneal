-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FaultRouteSpec
import EditFault
import WalkProgressLaws
import LookupHeight
import EntryInstances
import TreeCheckVerify

namespace TableProgress.Fault
open Spec Dispatch TreeFlow

-- Recurse on the selected child, never on a precomputed mutation.
-- Stop at the first denied fetch, not at a later denied sibling.
private theorem chain {w k p x} (path : Scan.Down w (.before k) p x)
    (b v e q past sum right) (bad : failure w past (pages x) = some q) :
    ∃ page, w.store p = some page ∧ Chain b w k v e past p page sum right x q := by
  induction path generalizing past sum right with
  | @tip p page xs i stored fields slot =>
    change failure w past [p] = some q at bad
    rw [failure] at bad
    cases allow : w.allow past p with
    | true => rw [ite_eq_left allow, failure] at bad; contradiction
    | false =>
      rw [ite_eq_right (by rw [allow]; decide)] at bad
      cases bad
      exact ⟨_, stored, .stop allow stored⟩
  | @step p page used ps ks i child x stored fields slot index bytes rest ih =>
    change failure w past (p :: pages x) = some q at bad
    rw [failure] at bad
    refine ⟨_, stored, ?_⟩
    cases allow : w.allow past p with
    | false =>
      rw [ite_eq_right (by rw [allow]; decide)] at bad
      cases bad
      exact .stop allow stored
    | true =>
      rw [ite_eq_left allow] at bad
      let a : Branch := ⟨w.cfg, p, page, ps, ks⟩
      obtain ⟨data, _, lower⟩ := ih (p :: past) (a.sum i)
        (right && decide (i = ps.length - 1)) bad
      obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp index
      exact .step allow stored fields slot index bytes (frame b _ _ _ fields.header.kind bound) lower

theorem law : Law := by
  refine ⟨(Direct.production TreeCheck.production).1.2, ?_⟩
  intro f c cmp types order
  constructor
  · intro k v e tk tv fits
    exact ⟨noLeaf _ _ _ _ _ (types.1.trans types.2.symm), failedInsert tk tv fits _ _ _ _⟩
  intro s allow h t tree small k legal
  have tk : Point.typed f k := by
    intro fixed
    exact legal.2 8 (types.1.trans (by rw [fixed]; rfl))
  let w : Scan.World := ⟨c, s, cmp, Scan.probes f c cmp, allow⟩
  have height := Nat.le_of_lt (Point.height tree small)
  obtain ⟨x, l, r, contents, cut, gap, down, _⟩ :=
    (WalkProgress.law w order (Scan.pointRouting f order)).1 h t height tree
      (.before k) legal [] none false []
  refine ⟨x, l, r, contents, cut, gap, down, ?_, ?_⟩
  · rw [pages, List.length_append, List.length_map, gap.length]; rfl
  intro q bad sum e root
  refine ⟨failedRemove tk _ _ _ _, ?_⟩
  intro v
  obtain ⟨page, _, trace⟩ := chain down (!f) v e q [] sum true bad
  refine ⟨page, trace, ?_, fun tv fits => failedInsert tk tv fits _ _ _ _⟩
  split
  · exact denied ..
  · exact refusedRoot ..

end TableProgress.Fault
