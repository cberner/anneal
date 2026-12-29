-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateCheckSpec
import FrameTransfer
import ReachNext
import OldGuard
import Readback
import UpdateInsert
import UpdateDelete
import UpdateClient
import PointLaws
import EntryInstances
import DispositionProofs

namespace Update
open Spec TreeFlow

theorem projected (pages : PageLog.Law) (leaf : LeafCall.Law) (pack : TreeFlow.Rebuild.Law)
    {fixed c cmp pick ins del} (types : fixed = true → Point.Types fixed c)
    (order : KeyOrder c cmp) (widths : c.keyWidth = c.valueWidth)
    (put : Direct.InsertBytes ins c pick) (erase : Direct.DeleteKey del c pick) :
    Law fixed c cmp pick ins del :=
  ⟨⟨selection order, oldReads types, Readback.law (Point.projected types order widths)⟩,
    inserts types order pages leaf pack put,
    deletes types order pages (TreeFlow.Repair.law pages (PageLog.deleteWith pages)
      (TreeFlow.Rebuild.packed pages PageLog.leafPlan BuilderSplit.leaf)
      (TreeFlow.Lift.pack pages PageLog.branchPlan BuilderSplit.branch)) erase⟩

theorem laws (pages : PageLog.Law) (leaf : LeafCall.Law) (pack : TreeFlow.Rebuild.Law)
    {fixed c cmp pick ins del} (types : Point.Types fixed c) (order : KeyOrder c cmp)
    (put : Direct.InsertBytes ins c pick) (erase : Direct.DeleteKey del c pick) :
    Law fixed c cmp pick ins del :=
  projected pages leaf pack (fun _ => types) order (types.1.trans types.2.symm) put erase

theorem production (direct : Direct.Production)
    (leaf : LeafCall.Law) (pack : TreeFlow.Rebuild.Law) : Production := by
  have pages := direct.1.1.1.2.2.2.2.1
  refine ⟨⟨⟨code, Frame.transfer⟩, guardCode, Guard.dropCode,
    ⟨Reach.law, Reach.continues direct.1.1⟩, ?_⟩, Point.production,
    fun _ _ _ _ _ _ => laws pages leaf pack, ?_, ?_⟩
  · intro c
    exact ⟨⟨rfl, rfl, (direct.1.1.2.2.2 { c with valueWidth := some 8 }).1⟩,
      ⟨rfl, rfl, (direct.1.1.2.2.2 { c with valueWidth := none }).2⟩⟩
  · intro c
    let ⟨put, erase⟩ := (direct.2.1 c).2.2
    exact laws pages leaf pack ⟨rfl, rfl⟩
      (WordOrder.total { c with valueWidth := some 8 }) put erase
  · intro c
    let ⟨put, erase⟩ := (direct.2.2 c).2.2
    exact laws pages leaf pack ⟨rfl, rfl⟩
      (ByteKeys.total { c with keyWidth := none, valueWidth := none }) put erase

end Update
