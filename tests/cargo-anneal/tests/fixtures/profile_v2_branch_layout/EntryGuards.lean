-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryHitSpec

namespace Direct.CutPath
open Spec Dispatch TreeFlow PlanDelete PageLog

-- Start with the exact result constructed by the selected arm.
-- The two service paths must return it unchanged, alongside the
-- value guard built from the accessor's value range.
def Ready (prior : Data) (b : Bool) (s : Single) (own : Bool) (d : Disposition) :=
  let node := s.a.outcome (one s.i) d
  let out := success (.fields [node, absent, prior])
  let start := pack [(1, helper s.c), (2, s.a.old), (3, .word s.i),
    (4, boolean false), (6, s.a.rd), (27, boolean own), (84, node)]
  Resume.untilCall (erase b)
    (.call 60 [s.a.rd, .word s.i] (present (.fields [s.keySpan, s.valueSpan])) ::
      if own then [number b s, shared s, Path.release s.p s.page] else [])
    (guards prior b s own out) 47 start

theorem ready (prior : Data) (b : Bool) (s : Single) (own : Bool) (d : Disposition) :
    Ready prior b s own d := by
  cases own with
  | false =>
    cases b <;> refine .call rfl (.jump rfl (.jump rfl
      (.cut ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩)))
    all_goals
      refine .call rfl (.cut ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩)
      exact .call rfl (.jump rfl (.jump rfl (.done rfl rfl)))
  | true =>
    cases b <;> refine .call rfl (.jump rfl (.jump rfl (.call rfl
      (.call rfl (.call rfl
      (.cut ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩))))))
    all_goals
      refine .call rfl (.cut ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩)
      exact .call rfl (.jump rfl (.jump rfl (.done rfl rfl)))

def Moved (prior : Data) (b : Bool) (s : Single) (own : Bool) (d : Disposition) :=
  let node := s.a.outcome (one s.i) d
  let out := success (.fields [node, absent, prior])
  let start := pack [(1, helper s.c), (2, s.a.old), (3, .word s.i),
    (4, boolean false), (6, s.a.rd), (18, s.a.result d), (27, boolean own)]
  Resume.untilCall (erase b) (transfer b s own d)
    (guards prior b s own out) 37 start

theorem moved (prior : Data) (b : Bool) (s : Single) (own : Bool) (d : Disposition) :
    Moved prior b s own d := by
  cases d
  · cases b <;> refine .jump rfl (.jump rfl
      (.trim [1, 2, 3, 4, 6, 27, 84] ?_))
    · exact ready prior false s own .delete
    · exact ready prior true s own .delete
  · cases b <;> refine .jump rfl (.call rfl (.jump rfl
      (.trim [1, 2, 3, 4, 6, 27, 84] ?_)))
    · exact ready prior false s own .merge
    · exact ready prior true s own .merge
  · cases b <;> refine .jump rfl (.call rfl (.jump rfl (.jump rfl
      (.jump rfl (.jump rfl (.trim [1, 2, 3, 4, 6, 27, 84] ?_))))))
    · exact ready prior false s own .rebuild
    · exact ready prior true s own .rebuild

end Direct.CutPath
