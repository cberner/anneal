-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryEdgeSpec
import EntryFinalize

namespace Direct.AtLeaf
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.LeafCall PlanDelete

private theorem finishLarge (b : Bool) (a : Source) (i : Nat) (kv : Entry)
    (p : Page) (k : Bytes) :
    let es := if i = 0 then [get a 0 kv, key kv, separator a.k kv.1 k]
      else above a kv k
    Run (Path.insert b) (success (double a p k (decide (i = 0))).arg)
      33 (Dispatch.pack [(2, old a), (3, .word a.sum.toNat), (4, .bytes a.k),
        (13, rd a), (19, .word i), (52, num p), (62, guard 0), (912, boolean true)])
      (es ++ [number b a, Path.release a.p a.page]) := by
  dsimp only
  by_cases first : i = 0
  · rw [ite_eq_left first, decide_eq_true first]
    cases b <;> exact .yes rfl first (.call rfl (.jump rfl (.call rfl
      (.call rfl (.jump rfl (
        .call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
        .jump rfl (.call (Repair.lateCall 225 rfl) (.done rfl rfl)))))))))))))
  rw [ite_eq_right first, decide_eq_false first]
  cases b <;> exact .no rfl first (.call rfl (.call rfl (.call rfl (.jump rfl
    (.call rfl (
        .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
        .call (Repair.lateCall 225 rfl) (.done rfl rfl))))))))))))

theorem largePage (b : Bool) (a : Source) (x : Slot) (kv : Entry)
    (p : Page) (bs k : Bytes) :
    Large b a x kv p bs k := by
  unfold Large
  dsimp only
  rw [List.append_assoc (newPage b a p bs)]
  cases b <;> refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
  all_goals refine .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
      .jump rfl (.jump rfl (.jump rfl (.call rfl (.call rfl (
      .call rfl (.call rfl (.call rfl (.call rfl (.jump rfl (
      .call rfl (.trim [2, 3, 4, 13, 19, 52, 62, 912] ?_))))))))))))))))
  · exact finishLarge false a x.i kv p k
  · exact finishLarge true a x.i kv p k

private theorem finishAppend (b : Bool) (a : Source) (p : Page) (k : Bytes) :
    Run (Path.insert b) (success (double a p k false).arg) 164
      (Dispatch.pack [(2, old a), (3, .word a.sum.toNat), (295, .bytes k),
        (323, num p), (333, guard 0), (912, boolean true)])
      [number b a, Path.release a.p a.page] := by
  cases b <;> exact .call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
        .jump rfl (.jump rfl (.call (Repair.lateCall 225 rfl)
        (.done rfl rfl))))))))

theorem appended (b : Bool) (a : Source) (x : Slot) (kv : Entry)
    (p : Page) (bs k : Bytes) :
    Append b a x kv p bs k := by
  cases b <;> refine .call rfl (.call rfl (.call rfl (.jump rfl (.cut ?_))))
  all_goals refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
  all_goals refine .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
      .jump rfl (.jump rfl (.jump rfl (.call rfl
      (.trim [2, 3, 5, 295, 314, 323, 912] ?_)))))))))
  all_goals change Dispatch.Path _ _ _ 157 (Dispatch.pack
    [(2, old a), (3, .word a.sum.toNat), (5, .bytes a.v), (295, .bytes k),
      (314, writable p), (323, num p), (912, boolean true)]) _
  all_goals refine .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
      .jump rfl (.call rfl (.trim [2, 3, 295, 323, 333, 912] ?_)))))))
  · exact finishAppend false a p k
  · exact finishAppend true a p k

end Direct.AtLeaf
