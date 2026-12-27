-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryInnerSpec
import EntrySend
import Init.Data.List.Lemmas

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget

variable {a : Pair} {x : Child} {v : Parts} {out : Data} {es : List Event}
  {b : Bool} {stop : Resume.Next}

theorem startOne (ok : a.p.Adjacent)
    (rest : loop b (a.start x) (fun _ => False) stop 0 es) :
    Started b a.p (a.start x).job.input
      (Resume.untilCall (repair b) (branchView b a ++ es) stop) := by
  have bound := ok.peer
  have next (j : Nat) (eq : j = a.p.neighbor) :
      Resume.untilCall (repair b) (branchView b a ++ es) stop 202
        (Dispatch.pack (live a.p (a.start x).job.input ++
          [(387, num x.1), (388, .word x.2.toNat), (389, .word j)])) := by
    cases eq
    cases b <;> refine .call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
      (.jump rfl (.call rfl (.call rfl (.call rfl (.yes rfl bound (.call rfl
      (.jump rfl (.jump rfl
      (.trim [1, 2, 3, 4, 5, 32, 36, 387, 388, 389,
        394, 408, 423] ?_)))))))))))))
    all_goals exact rest
  refine enter b a.p 3 [num x.1, .word x.2.toNat] ?_
  by_cases first : a.p.i = 0
  · have peer : a.p.neighbor = 1 := by rw [Parent.neighbor, ite_eq_left first]
    cases b <;> refine .jump rfl (.yes rfl first (.jump rfl
      (.trim [1, 2, 3, 4, 5, 32, 36, 387, 388, 389] ?_)))
    all_goals exact next _ peer.symm
  have sub := Nat.not_lt_of_ge (Nat.pos_of_ne_zero first)
  have peer : a.p.neighbor = a.p.i - 1 := by rw [Parent.neighbor, ite_eq_right first]
  cases b <;> refine .jump rfl (.no rfl first (.check rfl sub (.jump rfl
    (.trim [1, 2, 3, 4, 5, 32, 36, 387, 388, 389] ?_))))
  all_goals exact next _ peer.symm

theorem startGroup (ok : a.p.Adjacent)
    (rest : loop b (a.partialGroup v) (fun _ => False) stop 0 es) :
    Started b a.p (a.partialGroup v).job.input
      (Resume.untilCall (repair b) (branchView b a ++ es) stop) := by
  have bound := ok.peer
  have next (j : Nat) (eq : j = a.p.neighbor) :
      Resume.untilCall (repair b) (branchView b a ++ es) stop 303
        (Dispatch.pack (live a.p (a.partialGroup v).job.input ++
          [(577, v.childrenArg), (578, v.keysArg), (579, .word j)])) := by
    cases eq
    cases b <;> refine .call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
      (.jump rfl (.call (lateCall 205 rfl) (.call rfl (.call rfl (.yes rfl bound (.call rfl
      (.jump rfl (.jump rfl
      (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579,
        584, 598, 613] ?_)))))))))))))
    all_goals exact rest
  refine enter b a.p 2 [v.childrenArg, v.keysArg] ?_
  by_cases first : a.p.i = 0
  · have peer : a.p.neighbor = 1 := by rw [Parent.neighbor, ite_eq_left first]
    cases b <;> refine .jump rfl (.yes rfl first (.jump rfl
      (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579] ?_)))
    all_goals exact next _ peer.symm
  have sub := Nat.not_lt_of_ge (Nat.pos_of_ne_zero first)
  have peer : a.p.neighbor = a.p.i - 1 := by rw [Parent.neighbor, ite_eq_right first]
  cases b <;> refine .jump rfl (.no rfl first (.check rfl sub (.jump rfl
    (.trim [1, 2, 3, 4, 5, 32, 36, 577, 578, 579] ?_))))
  all_goals exact next _ peer.symm

end Direct.Repair
