-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryNearStart
import Init.Data.List.Lemmas

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget

variable {a : Leaves} {out : Data} {es : List Event}
  {b : Bool} {stop : Resume.Next}

private theorem closeSpare (b : Bool) (a : Leaves) (out : Data) :
    Run (repair b) (success out) 438
      (Dispatch.pack [(0, success out), (4, a.m.job.input), (123, .bytes a.page),
        (124, a.sel), (154, a.m.peer), (196, writable a.q), (851, .word 0),
        (852, .word 0)])
      [drop a.q, Path.release a.m.q a.peer, .call 20 [.bytes a.page] unit] := by
  cases b <;> exact .call rfl (.jump rfl (.call rfl (.jump rfl (.call rfl
    (.jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.jump (late 226 rfl) (.done rfl rfl))))))))))

theorem spared (b : Bool) (ok : a.p.Adjacent) (many : 1 < a.cut.n)
    (len : a.ids.length ≤ a.cut.n) (large : a.large)
    {e u ts} (f : Finalize a.c e a.exchanged u ts) : Spared b a u := by
  have tail := closeSpare b a u.arg
  refine ⟨finished b f, ?_⟩
  rw [← List.append_nil (lookup b a)]
  apply startNear ok many len
  cases b <;> refine .yes rfl large
    (.cut ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩)
  all_goals
    refine .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (.jump rfl
      (.jump rfl (.jump rfl (.call (lateCall 196 rfl) (.call rfl (.call rfl
      (.trim [1, 2, 4, 5, 36, 123, 124, 154, 196] ?_)))))))))))
    change Run _ _ 106 (Dispatch.pack
      [(1, helper a.c), (2, a.p.a.old), (4, a.m.job.input), (5, num a.p.parent),
       (36, branchBuilder), (123, .bytes a.page), (124, a.sel),
       (154, a.m.peer), (196, writable a.q)]) _
    refine .call rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
      (.call (lateCall 197 rfl) (.call rfl (.jump rfl
      (.trim [0, 4, 123, 124, 154, 196, 851, 852] ?_))))))))
    exact tail

end Direct.Repair
