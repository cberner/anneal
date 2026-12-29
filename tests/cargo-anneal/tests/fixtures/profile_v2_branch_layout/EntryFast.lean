-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryFastSpec
import EntryFinalize

namespace Direct.AtLeaf
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.LeafCall PlanDelete

private theorem done (b : Bool) (a : Source) (i : Nat) (out : Bytes)
    (prev : Option Data) :
    let r : Result := ⟨(a.p, stale), none, guard 0, prev⟩
    Run (Path.insert b) (success r.arg) 78
      (Dispatch.pack [(5, .bytes a.v), (19, .word i), (121, num a.p),
        (123, r.saved), (137, writable a.p), (912, boolean false)])
      (current b a i out) := by
  cases b <;> exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
      .jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl (.done rfl rfl))))))))))))))

theorem edited (prior : Data) (b : Bool) (a : Source) (x : Slot) (kv : Entry) (out : Bytes) :
    Fast prior b a x kv out := by
  cases x with
  | mk i found right own =>
    cases found with
    | false =>
      cases b <;> refine .call rfl (.jump rfl (.jump rfl (.call rfl (.call rfl (
          .jump rfl (.jump rfl (.jump rfl (.call rfl (.call rfl (
          .call rfl (.call rfl (.jump rfl (.call rfl (.jump rfl
          (.trim [5, 19, 121, 123, 137, 912] ?_)))))))))))))))
      · exact done false a i out none
      · exact done true a i out none
    | true =>
      cases b <;> refine .call rfl (.jump rfl (.call rfl (.jump rfl (.call rfl
      (.cut ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩)))))
      all_goals refine .call rfl (.jump rfl (.call rfl (.call rfl (.jump rfl (
          .jump rfl (.jump rfl (.call rfl (.call rfl (.call rfl (
          .call rfl (.jump rfl (.call rfl (.jump rfl
          (.trim [5, 19, 121, 123, 137, 912] ?_))))))))))))))
      · exact done false a i out (some prior)
      · exact done true a i out (some prior)

end Direct.AtLeaf
