-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryEdits
import EntryRise
import EntrySplice
import EntrySpliceEnd

namespace Direct.Rise
open Spec Dispatch TreeFlow PageLog TreeFlow.Grow TreeFlow.Cascade

theorem linked (b : Bool) :
    AtLeaf.Linked b (if b then ByteProgram.program else WordProgram.program) := by
  cases b <;> refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  all_goals rfl

theorem joined (b : Bool) {l r d u ts} (seen : Lift.Visited l)
    (choice : Return l r d u ts) : Joined b l r u ts := by
  cases choice with
  | same empty eq => exact .keep empty eq (unchanged b empty)
  | inplace empty ne => exact .patch empty ne (inplace b empty)
  | clone empty ne g room => exact .clone empty ne g (duplicate b g empty room.2)
  | rebuild k y extra fit =>
    have sent : (Lift.Add.mk l r k y).sibling = r := by
      cases r with
      | mk left other inserted old =>
        cases extra
        rfl
    refine .rebuild k y extra sent (Splice.prepared b _ seen) ?_
    cases fit with
    | single small g _ => exact .single g (Splice.build b _ _ small)
    | split big g h _ _ => exact .split g h (Splice.split b _ _ _ big)

theorem written (b : Bool) (pages : PageLog.Law) {d s a right r rs ids}
    (base : RemovePath.Inputs a.c d s)
    (plan : Plan d s a right r rs ids) :
    Written b d s a right r rs ids := by
  induction plan with
  | tip t op choice =>
    have start : t.Start d s :=
      ⟨base.1, base.2.1, base.2.2, op.whereAt, op.saved, op.input⟩
    obtain ⟨first, ran⟩ := AtLeaf.edits b (LeafCall.law pages) start op choice
    exact .tip t op choice first ran
  | step l op _ outside choice ih =>
    have seen : Lift.Visited l := Lift.visited pages (d := d) (s := s)
      ⟨base.1, base.2.1, base.2.2, op.whereAt, op.saved, op.child⟩
    exact .step l op (ih base) outside choice
      (Path.follow b l _ seen) (joined b seen choice)

end Direct.Rise
