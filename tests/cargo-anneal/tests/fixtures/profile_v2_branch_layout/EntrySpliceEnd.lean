-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntrySpliceSpec
import EntryFinalize

namespace Direct.Splice
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.Lift PlanDelete

private theorem discard (byte : Bool) (x : Add) (out : Result) :
    Resume.untilCall (Path.insert byte) (retire byte x)
      (Rise.finish byte x.sibling.extra [] out)
      427 (Dispatch.pack [(1, helper x.l.c), (2, x.a.old),
        (603, x.sibling.arg), (826, out.arg)]) := by
  cases byte <;> refine .call rfl (.call rfl (.call rfl (.cut ?_)))
  all_goals refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
  all_goals exact .jump (Repair.late 206 rfl) (.jump rfl (.done rfl rfl))

theorem build (byte : Bool) (x : Add) (p : Page) (fit : ¬x.split) :
    Built byte x p := by
  cases byte <;> refine .call rfl (.no rfl fit
    (.call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (
        .call rfl (.jump rfl (.trim [1, 2, 603, 826] ?_)))))))))
  · exact discard false x (forward x.r (p, stale) none)
  · exact discard true x (forward x.r (p, stale) none)

theorem split (byte : Bool) (x : Add) (p q : Page) (big : x.split) :
    Split byte x p q := by
  let out := forward x.r (p, stale) (some (Cascade.middle x, q, stale))
  cases byte <;> refine .call rfl (.yes rfl big
    (.call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (
        .jump rfl (.cut ?_))))))))
  all_goals refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
  all_goals refine .call rfl (.call rfl (.jump rfl (.call rfl (.jump rfl
  (.trim [1, 2, 603, 826] ?_)))))
  · exact discard false x out
  · exact discard true x out

end Direct.Splice
