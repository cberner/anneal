-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryCommit
import PackingCheckVerify

namespace Direct
open Spec

-- Checking that the reserved root slot is out of range does not
-- require normalizing the length of the entire local type list.
private theorem bounded (b : Trusted.MirAst.Body) (h : b.locals.drop 999 = []) :
    b.locals.length < 1000 :=
  Nat.lt_succ_of_le (List.drop_eq_nil_iff.mp h)

private theorem linked : Linked := by
  refine ⟨Rise.linked false, Rise.linked true,
    Repair.linked false, Repair.linked true,
    Repair.builders false, Repair.builders true,
    Repair.readers.1, Repair.readers.2,
    CutPath.linked false, CutPath.linked true, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, bounded WordProgram.body_165 rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, bounded ByteProgram.body_165 rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, rfl⟩

-- The two specializations have matching blocks after projection.
-- In particular both K and V use the same concrete width operation.
theorem production (law : TreeCheck.Production) : Production := by
  have repair := TreeFlow.Repair.law PageLog.law PageLog.deleteLaw
    (TreeFlow.Rebuild.packed PageLog.law PageLog.leafPlan BuilderSplit.leaf)
    (TreeFlow.Lift.pack PageLog.law PageLog.branchPlan BuilderSplit.branch)
  refine ⟨⟨law, linked⟩, ?_, ?_⟩
  · intro c
    have tree := (law.2.2.2 { c with valueWidth := some 8 }).1
    refine ⟨?_, ?_, insertBytes rfl PageLog.law rfl tree,
      deleteKey rfl PageLog.law repair tree⟩
    · exact ⟨rfl, rfl, bounded WordProgram.body_184 rfl, List.cons_ne_nil _ _⟩
    · exact ⟨rfl, rfl, bounded WordProgram.body_192 rfl, List.cons_ne_nil _ _⟩
  · intro c
    have tree := (law.2.2.2 { c with valueWidth := none }).2
    refine ⟨?_, ?_, insertBytes rfl PageLog.law rfl tree,
      deleteKey rfl PageLog.law repair tree⟩
    · exact ⟨rfl, rfl, bounded ByteProgram.body_184 rfl, List.cons_ne_nil _ _⟩
    · exact ⟨rfl, rfl, bounded ByteProgram.body_192 rfl, List.cons_ne_nil _ _⟩

end Direct
