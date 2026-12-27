-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryEdgeSpec
import LeafMiss

namespace Direct.AtLeaf
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.LeafCall
open PlanDelete BuilderBudget

variable {x : Slot} {a : Source}

private theorem endTest (b : Bool) (right : x.right = true) (pos : x.i = n a)
    (safe : Checked a) (pc : Nat) (yes : LeafCall.split a → pc = 142)
    (no : ¬LeafCall.split a → pc = 168) : Edge b a x pc := by
  have countOK := Nat.not_le_of_lt safe.1
  have total := Nat.lt_trans safe.2 (show 2 ^ 63 < 2 ^ 64 by decide)
  have bytesOK := Nat.not_le_of_lt total
  have keyOK := Nat.not_le_of_lt
    (Nat.lt_of_le_of_lt (Nat.le_add_right (payload a + a.k.length) a.v.length) total)
  cases x with
  | mk i found last own =>
    cases right
    unfold Edge
    dsimp only
    rw [ite_eq_left pos]
    cases b <;> refine .jump rfl (.call rfl (.yes rfl pos (.call rfl
      (.check rfl countOK (.call rfl (.call rfl (.jump rfl
      (.check rfl keyOK (.jump rfl (.check rfl bytesOK (.call rfl
      (.call rfl (.call rfl (.call rfl ?_))))))))))))))
    all_goals
      by_cases required : 1 < n a + 1 ∧
        (a.c.pageSize < keyStart a.c (n a + 1) + bytes a ∨ 65535 < n a + 1)
      · exact .yes rfl required (.cut ⟨(yes required).symm, _, _, rfl, rfl, rfl⟩)
      exact .no rfl required (.jump rfl
        (.cut ⟨(no required).symm, _, _, rfl, rfl, rfl⟩))

theorem atEnd (b : Bool) (safe : Checked a) (ok : x.Append a) : Edge b a x 142 :=
  endTest b ok.1 ok.2.1 safe _ (fun _ => rfl) (fun h => False.elim (h ok.2.2))

theorem build (b : Bool) (safe : Checked a) (no : ¬x.Append a) :
    Edge b a x 168 := by
  cases x with
  | mk i found right own =>
    cases right with
    | false => cases b <;> exact .jump rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)
    | true =>
      by_cases endPos : i = n a
      · exact endTest b rfl endPos safe 168
          (fun h => False.elim (no ⟨rfl, endPos, h⟩)) (fun _ => rfl)
      unfold Edge
      dsimp only
      rw [ite_eq_right endPos]
      cases b <;> exact .jump rfl (.call rfl (.no rfl endPos (.jump rfl
        (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩))))

end Direct.AtLeaf
