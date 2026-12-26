-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SingleFlowSpec
import CutBulk

namespace TreeFlow.Single
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

def state (s : Single) (allow own want : Bool) (d : Disposition) :=
  pack [(1, helper s.c), (2, s.a.old), (3, .word s.i), (4, boolean want),
    (5, boolean allow), (6, s.a.rd), (18, s.a.result d), (27, boolean own)]

def AtChoice (s : Single) (allow own want : Bool) (d : Disposition) :=
  Run body_91 (s.output allow own want d)
    10 (s.state allow own want d) (s.rest allow own want d)

theorem enter (s : Single) (allow own want : Bool) (d : Disposition)
    (hi : s.i < s.a.n) (next : s.AtChoice allow own want d) :
    s.Deletion allow own want d := by
  refine .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (.yes rfl hi
    (.call rfl (.call rfl (.call rfl
    (.trim [1, 2, 3, 4, 5, 6, 18, 27] ?_)))))))))
  exact next

theorem deferred (s : Single) : s.Deferred :=
  .call rfl (.done rfl rfl)

def ready (s : Single) (own want : Bool) (d : Disposition) :=
  let node := s.a.outcome (one s.i) d
  Run body_91 (success (.fields [node, wanted want, guard 11])) 47
    (pack [(1, helper s.c), (2, s.a.old), (3, .word s.i), (4, boolean want),
      (6, s.a.rd), (27, boolean own), (84, node)])
    (.call Site.entryRanges [s.a.rd, .word s.i] (present (.fields [s.keySpan, s.valueSpan])) ::
      s.giveBack own want)

theorem returnGuards (s : Single) (own want : Bool) (d : Disposition) :
    s.ready own want d := by
  cases own <;> cases want
  · exact .call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl
      (.call rfl (.call rfl (.jump rfl (.jump rfl (.done rfl rfl))))))))))
  · exact .call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (.call rfl
      (.jump rfl (.call rfl (.call rfl (.call rfl (.jump rfl (.jump rfl
      (.done rfl rfl))))))))))))
  · exact .call rfl (.jump rfl (.jump rfl (.call rfl (.call rfl (.jump rfl
      (.call rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
      (.done rfl rfl))))))))))))
  · exact .call rfl (.jump rfl (.jump rfl (.call rfl (.call rfl (.jump rfl
      (.call rfl (.jump rfl (.jump rfl (.call rfl (.call rfl (.jump rfl
      (.call rfl (.jump rfl (.jump rfl (.done rfl rfl)))))))))))))))

def moving (s : Single) (own want : Bool) (d : Disposition) :=
  let node := s.a.outcome (one s.i) d
  Run body_91 (success (.fields [node, wanted want, guard 11])) 37
    (pack [(1, helper s.c), (2, s.a.old), (3, .word s.i), (4, boolean want),
      (6, s.a.rd), (18, s.a.result d), (27, boolean own)])
    (s.move own want d)

theorem movePath (s : Single) (own want : Bool) (d : Disposition) :
    s.moving own want d := by
  cases d
  · exact .jump rfl (.jump rfl
      (.trim [1, 2, 3, 4, 6, 27, 84] (s.returnGuards own want .delete)))
  · exact .jump rfl (.call rfl (.jump rfl
      (.trim [1, 2, 3, 4, 6, 27, 84] (s.returnGuards own want .merge))))
  · exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 3, 4, 6, 27, 84] (s.returnGuards own want .rebuild))))))

def pending (s : Single) (want : Bool) :=
  Run body_91 (s.output true true want .rebuild) 24
    (pack [(1, helper s.c), (2, s.a.old), (3, .word s.i), (39, .word s.start),
      (40, .word s.stop), (45, wanted want)])
    [s.a.readNumber, s.a.prepare, .call Site.keyWidth [] (width s.c.keyWidth),
     .call Site.removeLater [writable s.p, .word s.start, .word (s.stop - s.start), .word s.i,
       width s.c.keyWidth] (guard 11)]

theorem setUp (s : Single) (want : Bool) (bounds : s.start ≤ s.stop) :
    s.pending want := by
  have sub := Nat.not_lt_of_ge bounds
  exact .call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (.check rfl sub
    (.call rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
    (.done rfl rfl)))))))))))

theorem changePath (s : Single) (want : Bool) (bounds : s.start ≤ s.stop) :
    s.AtChoice true true want .rebuild := by
  cases want with
  | false =>
    refine .jump rfl (.jump rfl (.call rfl (.yes rfl rfl (.call rfl (.jump rfl
    (.jump rfl (.jump rfl (.trim [1, 2, 3, 39, 40, 45] ?_))))))))
    exact s.setUp false bounds
  | true =>
    refine .jump rfl (.jump rfl (.call rfl (.yes rfl rfl (.call rfl (.jump rfl
    (.jump rfl (.call rfl (.jump rfl (.call rfl (.call rfl (.call rfl
    (.jump rfl (.trim [1, 2, 3, 39, 40, 45] ?_)))))))))))))
    exact s.setUp true bounds

theorem slow (s : Single) (allow own want : Bool) (d : Disposition)
    (off : Cut.fast allow own d = false) : s.AtChoice allow own want d := by
  unfold AtChoice rest output Cut.completed
  rw [off]
  cases allow with
  | false => exact .jump rfl (.trim [1, 2, 3, 4, 6, 18, 27] (s.movePath own want d))
  | true =>
    cases own with
    | false => exact .jump rfl (.jump rfl
        (.trim [1, 2, 3, 4, 6, 18, 27] (s.movePath false want d)))
    | true =>
      have skip : tag d ≠ 2 := by
        cases d
        · decide
        · decide
        · contradiction
      exact .jump rfl (.jump rfl (.call rfl (.no rfl skip (.jump rfl
        (.trim [1, 2, 3, 4, 6, 18, 27] (s.movePath true want d))))))

theorem choose (s : Single) (allow own want : Bool) (d : Disposition)
    (hi : s.i < s.a.n) (bounds : s.start ≤ s.stop) :
    s.Deletion allow own want d := by
  refine s.enter _ _ _ _ hi ?_
  cases off : Cut.fast allow own d with
  | false => exact s.slow _ _ _ _ off
  | true =>
    cases d
    · contradiction
    · contradiction
    · let ⟨left, right⟩ := (Bool.and_eq_true _ _).mp off
      rw [left, right]
      exact s.changePath want bounds

theorem lookup (s : Single) (key : Bytes) (allow own found : Bool) :
    s.Lookup key allow own found := by
  cases found
  · exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (.jump rfl
      (.call rfl (.jump rfl (.jump rfl (.done rfl rfl)))))))))
  · exact .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (.jump rfl
      (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.jump rfl (.done rfl rfl)))))))))))))

theorem execute (s : Single) (legal : Legal s.a.n s.a.ids)
    (bounds : s.start ≤ s.stop) : s.Execution :=
  ⟨s.a.execute (fun h => nomatch h) legal, s.deferred,
    fun _ _ _ => s.choose _ _ _ _ (legal.2 s.i (.head _)) bounds,
    fun _ _ _ => s.lookup _ _ _ _⟩

end TreeFlow.Single
