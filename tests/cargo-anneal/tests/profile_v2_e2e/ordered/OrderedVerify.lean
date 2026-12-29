-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ModeClient
import OrderedKeys

namespace Ordered
open Trusted.MirSemantics

-- Use the same controller proof, selected root and service inputs for
-- each operation. The exported theorem includes the full composition.
theorem verify : UnitTheoremV2 ⟨Captured.program, specs⟩ := by
  let ⟨scope, width, profile, present, entry, unique, safe, result⟩ := Update.verify
  have observations := production result.2.2.1.2.1
  exact ⟨scope, width, profile, present, entry, unique, safe,
    result, observations, general result.1.2.2.2.1,
    native observations result.2.2.2.1, CheckModes.checked⟩

theorem selectedModes {p : Trusted.MirAst.Program} (ok : specs.property p) :
    CheckModes.Selection :=
  CheckModes.selected ok.2.2.2.2

open Spec Direct.Example

-- Start both operations on the same populated store. The old guard
-- and the new reader must disagree after replacement, even when the
-- new value is empty. Deletion leaves no row in either direction.
theorem observeEdits {p : Trusted.MirAst.Program} (checked : specs.property p) :
    ∃ s, Created s ∧
      (∃ y root, Direct.Run backend bc (cache s) [⟨far, tip.edit⟩] y ∧
        Update.Guard.value y.read (Update.Guard.returned editCall content) =
          some content ∧
        Count false 1 root ∧
        Get false bc compareBytes y.read [] (some []) root ∧
        Range (reader false bc compareBytes y.read) root
          .unbounded .unbounded [([], [])]) ∧
      (∃ z y, Direct.Run backend bc (cache s) job.immediate z ∧
        Direct.Release backend bc z job y ∧
        Count false 0 none ∧
        Get false bc compareBytes y.read [] none none ∧
        Range (reader false bc compareBytes y.read) none
          .unbounded .unbounded []) := by
  obtain ⟨changes, observations, _, _⟩ := checked
  obtain ⟨_, _, _, s, created, _⟩ :=
    createOne changes.1.2.2.2.1 changes.2.2.1
  obtain ⟨t, items, ⟨y, replaced, _, saved, hit⟩, z, db, removed, dropped, _, gone⟩ :=
    publicRun changes.2.2.2.1 created
  have reads := observations.2.2.2.2.2.2.2 cfg
  obtain ⟨_, _, root, _, after⟩ := reads.edited _ _ _ _ _ _ _ _ _ hit
  obtain ⟨_, _, last, empty, missing⟩ := reads.edited _ _ _ _ _ _ _ _ _ gone
  rw [Update.singleton, items] at after missing
  have key : Point.typed false [] := fun h => nomatch h
  refine ⟨s, created, ⟨y, root, replaced, saved, after.len, after.get [] key,
    (after.range .unbounded .unbounded trivial trivial).2.2.2⟩,
    z, db, removed, dropped, ?_⟩
  cases last with
  | none => exact ⟨missing.len, missing.get [] key,
      (missing.range .unbounded .unbounded trivial trivial).2.2.2⟩
  | some _ => cases empty

end Ordered
