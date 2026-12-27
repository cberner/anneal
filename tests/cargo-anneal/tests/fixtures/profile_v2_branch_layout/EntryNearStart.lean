-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryNearSpec
import EntrySend
import Init.Data.List.Lemmas

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget

variable {a : Leaves} {out : Data} {es : List Event}
  {b : Bool} {stop : Resume.Next}

def decideNear (b : Bool) (a : Leaves) (stop : Resume.Next) :=
  fun es => Resume.untilCall (repair b) es stop 92
    (Dispatch.pack (live a.p a.m.job.input ++ stage a.m ++
      [(175, .test a.large)]))

theorem startNear (ok : a.p.Adjacent) (many : 1 < a.cut.n)
    (len : a.ids.length ≤ a.cut.n) (rest : decideNear b a stop es) :
    Started b a.p a.m.job.input
      (Resume.untilCall (repair b) (saved b a ++ (lookup b a ++ es)) stop) := by
  have bound := ok.peer
  have next (j : Nat) (eq : j = a.p.neighbor) :
      Resume.untilCall (repair b) (lookup b a ++ es) stop 76
        (Dispatch.pack (live a.p a.m.job.input ++
          [(123, .bytes a.page), (124, a.sel), (125, a.cut.rd),
           (137, .word a.cut.kept), (143, .word j)])) := by
    cases eq
    cases b <;> refine .call rfl (.yes rfl bound (.call rfl (.jump rfl
      (.call rfl (.jump rfl (.jump rfl (.jump rfl
      (.call (lateCall 195 rfl) (.call rfl (.call rfl (.call rfl
      (.call rfl (.call rfl
      (.trim [1, 2, 3, 4, 5, 32, 36, 123, 124, 125, 137, 143, 154, 168, 175]
        ?_))))))))))))))
    all_goals exact rest
  have sub := Nat.not_lt_of_ge len
  refine enter b a.p 1 [.bytes a.page, a.sel] ?_
  have cont :
      Resume.untilCall (repair b) (lookup b a ++ es) stop 72
        (Dispatch.pack (live a.p a.m.job.input ++
          [(123, .bytes a.page), (124, a.sel), (125, a.cut.rd),
           (142, .fields [.word a.cut.kept, .test (a.cut.n < a.ids.length)])])) := by
    by_cases first : a.p.i = 0
    · have peer : a.p.neighbor = 1 := by rw [Parent.neighbor, ite_eq_left first]
      cases b <;> refine .yes rfl first (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 123, 124, 125, 137, 143] ?_))
      all_goals exact next _ peer.symm
    have prev := Nat.not_lt_of_ge (Nat.pos_of_ne_zero first)
    have peer : a.p.neighbor = a.p.i - 1 := by rw [Parent.neighbor, ite_eq_right first]
    cases b <;> refine .no rfl first (.check rfl prev (.jump rfl
      (.trim [1, 2, 3, 4, 5, 32, 36, 123, 124, 125, 137, 143] ?_)))
    all_goals exact next _ peer.symm
  cases b <;> refine .jump rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.call rfl (.yes rfl many (.call rfl (.call rfl (.check rfl sub
    (.trim [1, 2, 3, 4, 5, 32, 36, 123, 124, 125, 142] ?_))))))))))
  all_goals exact cont

end Direct.Repair
