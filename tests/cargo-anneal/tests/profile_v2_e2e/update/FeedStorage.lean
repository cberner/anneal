-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FeedPosition
import EntryPrimitiveInsert
import EntryPrimitiveRepair

namespace Update.Feed
open Spec TreeFlow TreeEdit PageLog TreeFlow.Grow TreeFlow.Cascade
open Direct.Primitive

-- A grant accepted at a local call remains accepted when its caller
-- also records which live pages the descent reached.
theorem useReply {α : Type} {a : Action α} {good before after : α → Prop}
    (ok : Ensures a good) (run : a before)
    (next : ∀ x, before x → after x) : a after := by
  obtain ⟨x, ret, _, done⟩ := ok _ run
  exact (ret _).mpr (next x done)

private theorem singleton (f : Direct.Primitive.Feed) (pick : Separator)
    (d : Directory) (t : Tip) (make) :
    Ensures (beside f pick d t make) (fun _ => True) := by
  apply needs
  intro _
  unfold edge
  split
  · apply thenGives (between _ _ _)
    exact fun _ _ => needs fun _ => gives trivial
  · apply thenGives (between _ _ _)
    exact fun _ _ => needs fun _ => gives trivial

theorem leafGrants (f : Direct.Primitive.Feed) (pick : Separator)
    (d : Directory) (t : Tip) :
    Ensures (editLeaf f pick d t) (fun _ => True) := by
  apply selects
  · exact fun _ => singleton _ _ _ _ _
  intro _
  apply selects
  · exact fun _ => gives trivial
  intro _
  apply selects
  · exact fun _ => needs fun _ => gives trivial
  intro _
  apply selects
  · exact fun _ => singleton _ _ _ _ _
  intro _
  apply thenGives (leaves f pick d t.a.c t.rows 0)
  intro z _
  cases z.1 <;> exact gives trivial

theorem parentGrants (f : Direct.Primitive.Feed) (d : Directory) (l : Lift.Layer)
    (r : Result) (n : Nat) : Ensures (editParent f d l r n) (fun _ => True) := by
  unfold editParent
  cases r.sibling with
  | none =>
    apply selects
    · exact fun _ => gives trivial
    intro _
    cases f.owns l.p with
    | false => exact needs fun _ => gives trivial
    | true => exact gives trivial
  | some pair =>
    obtain ⟨key, child⟩ := pair
    apply thenGives (branches f d l.c (Lift.Add.mk l r key child).parts n)
    intro z _
    cases z.1 <;> exact gives trivial

end Update.Feed
