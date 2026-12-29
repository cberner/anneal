-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryCopySpec

namespace Direct.AtLeaf
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.LeafCall PlanDelete

theorem copied (prior : Data) (b : Bool) (a : Source) (x : Slot) (kv : Entry) (q : Page)
    (buf : Bytes) (hit : x.found = true) (same : kv.2.length = a.v.length)
    (size : buf.length = a.page.length)
    (span : lo a x.i ≤ hi a x.i ∧ hi a x.i ≤ a.page.length ∧
      a.v.length = hi a x.i - lo a x.i) : Copy prior b a x kv q buf := by
  have full : 0 ≤ buf.length ∧ buf.length ≤ buf.length ∧
      a.page.length = buf.length - 0 :=
    ⟨Nat.zero_le _, Nat.le_refl _, size.symm⟩
  cases x with
  | mk i found right own =>
    change found = true at hit
    cases hit
    cases b <;> refine .jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl (
        .jump rfl (.yes rfl same (.call rfl (.jump rfl (.jump rfl (
        .call rfl (.jump rfl (.call rfl (.jump rfl (.cut ?_))))))))))))))
    all_goals refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
    all_goals refine .call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl
    (.trim [1, 2, 5, 198, 207, 208, 213, 231] ?_)))))
    all_goals change Dispatch.Path _ _ _ 114 (Dispatch.pack
      [(1, helper a.c), (2, old a), (5, .bytes a.v), (198, num a.p),
       (207, .word (lo a i)), (208, .word (hi a i)), (213, writable q),
       (231, .page buf)]) _
    all_goals refine .call rfl (.copy rfl full (.call rfl
      (.check rfl ⟨span.1, span.2.1⟩ (.copy rfl span
      (.call rfl (.jump rfl (.call rfl (.cut ?_))))))))
    all_goals refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
    all_goals exact .call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
        .jump rfl (.done rfl rfl))))))

theorem proceed (b : Bool) (a : Source) (x : Slot) (kv : Entry)
    (different : x.found = true → kv.2.length ≠ a.v.length) :
    Proceed b a x kv := by
  cases x with
  | mk i found right own =>
    cases found with
    | false => cases b <;> exact .jump rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)
    | true =>
      cases b <;> exact .jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl (
          .jump rfl (.no rfl (different rfl) (.jump rfl
          (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩))))))))

end Direct.AtLeaf
