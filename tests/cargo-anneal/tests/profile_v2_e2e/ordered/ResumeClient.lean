-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedSpec
import SpliceRaised
import SpliceRedirect
import WordOrder

namespace InsertRun.Resume.Examples
open Spec TreeEdit PageLog
open Flush.Sample

-- Flush four entries into an empty tree. The reader must start
-- again at the new two-level root, in both directions.
theorem growth {p} (checked : Ordered.specs.property p) :
    Produced ∧ seed.Installed (page 6 2) ∧
    ∃ t : View, t.root = page 6 2 ∧ t.rows = four ∧
      ∀ d tb, Restores tb true words store 2 t (live d start) := by
  have resume := checked.2.2.2.2.1.resume
  obtain ⟨_, nodes, installed, _, _, db, run, present, free, _, _, t, root, _, _, _,
    same⟩ :=
    resume true seed empty blank start (WordOrder.total base) ⟨rfl, rfl⟩
      (MapProof.separator_law.2.1 _) initial cursor supply.1
  rw [shape.2.2.2.2] at nodes
  cases nodes
  change PageLog.execute words blank seed.log = some db at run
  unfold Produced store
  rw [run]
  exact ⟨⟨rfl, fixed, free, present⟩, installed, t, root, (same true).1,
    fun d => (same d).2⟩

-- The old left branch ended at 3. Inserting 5 updates the root
-- separator. The two directions resume on opposite sides of 5.
theorem boundary {p} (checked : Ordered.specs.property p) :
    let b := batch store
    b.Installed (page 10 2) ∧
      ∃ db, ∃ t : View, PageLog.execute words store b.log = some db ∧
        t.root = page 10 2 ∧ t.rows.length = 5 ∧
        ∀ tb, Restores tb true words db 2 t (live false gap) ∧
          Restores tb true words db 2 t (live true gap) := by
  have resume := checked.2.2.2.2.1.resume
  have made := (growth checked).1
  obtain ⟨_, nodes, installed, _, _, db, run, _, _, _, _, t, root, _, _, count,
    same⟩ :=
    resume true (batch store) prior store gap (WordOrder.total base) ⟨rfl, rfl⟩
      (MapProof.separator_law.2.1 _) (ready made) (aligned made) extra
  rw [shapeAfter.2.2.2.1] at nodes
  cases nodes
  exact ⟨installed, db, t, run, root, count, fun tb =>
    ⟨(same false).2 tb, (same true).2 tb⟩⟩

-- The next leaf starts at [5]. The pending variable-width key
-- determines both positions even though the opening successor exists.
theorem variableKey (tb : Bool) :
    target (program tb) (live false Flush.Variable.gap).repr = some (.afterKey [2, 1]) ∧
    target (program tb) (live true Flush.Variable.gap).repr = some (.before [2, 1]) := by
  cases tb <;> exact ⟨rfl, rfl⟩

end InsertRun.Resume.Examples
