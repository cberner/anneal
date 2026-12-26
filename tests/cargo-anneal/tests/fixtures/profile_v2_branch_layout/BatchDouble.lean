-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BatchSpec
import Init.Data.List.Lemmas

namespace TreeFlow.Rebuild
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget LeafCall

def answer (x : Slot) (p q : Page) (sep : Bytes) :=
  result x p (some (sep, q, stale))

def startSplit (a : Source) (x : Slot) (p q : Page) (k : Bytes) :=
  Dispatch.pack [(5, .bytes a.v), (19, .word x.i), (475, writable p),
    (476, .bytes k), (477, writable q), (487, .bytes k),
    (493, (answer x p q k).saved)]

def guards (a : Source) (x : Slot) (p q : Page) (l r : Bytes) :=
  let j := LeafEdit.count l
  let count := Event.call Site.pairCount [view a.c l] (.word j)
  built p :: built q :: (see a p l ++ [count] ++
    if x.i < j then guarded a p l x.i else guarded a q r (x.i - j))

theorem guardResult (a : Source) (x : Slot) (p q : Page) (k l r : Bytes) :
    Run body_102 (success (answer x p q k).arg) 262 (startSplit a x p q k)
      (guards a x p q l r) := by
  unfold guards
  dsimp only
  refine .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.call rfl
    (.trim [5, 19, 475, 476, 477, 487, 493, 530, 532, 540] ?_)))))))
  change Run _ _ 269
    (Dispatch.pack [(5, .bytes a.v), (19, .word x.i), (475, writable p),
      (476, .bytes k), (477, writable q), (487, .bytes k),
      (493, (answer x p q k).saved), (530, num p), (532, num q),
      (540, .word (LeafEdit.count l))]) _
  by_cases left : x.i < LeafEdit.count l
  · rw [ite_eq_left left]
    exact .yes rfl left (.call rfl (.call rfl (.call rfl (.call rfl (.call rfl
      (.jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
      (.jump rfl (.jump rfl (.done rfl rfl))))))))))))))
  rw [ite_eq_right left]
  exact .no rfl left (.call rfl (.call rfl (.call rfl (.call rfl (.check rfl left
    (.call rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
    (.jump rfl (.jump rfl (.jump rfl (.done rfl rfl)))))))))))))))

end TreeFlow.Rebuild

namespace TreeFlow.Rebuild
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget LeafCall

private theorem release (a : Source) (x : Slot) (p q : Page) (k l r : Bytes) :
    Run body_102 (success (answer x p q k).arg) 244
      (Dispatch.pack [(1, helper a.c), (2, old a), (5, .bytes a.v),
        (13, rd a), (19, .word x.i), (20, boolean x.found),
        (475, writable p), (476, .bytes k), (477, writable q), (487, .bytes k)])
      (retire a x ++ guards a x p q l r) := by
  cases x with
  | mk i found right own =>
    cases found with
    | false =>
      exact .call rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl
        (.trim [5, 19, 475, 476, 477, 487, 493] (guardResult a ⟨i, false, right, own⟩ p q k l r))))))
    | true =>
      cases own with
      | false =>
        exact .call rfl (.jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl
          (.call rfl (.call rfl (.jump rfl (.jump rfl
          (.trim [5, 19, 475, 476, 477, 487, 493] (guardResult a ⟨i, true, right, false⟩ p q k l r)))))))))))
      | true =>
        exact .call rfl (.jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl
          (.call rfl (.jump rfl (.call rfl (.call rfl (.jump rfl
          (.jump rfl
          (.trim [5, 19, 475, 476, 477, 487, 493] (guardResult a ⟨i, true, right, true⟩ p q k l r)))))))))))))

theorem two (a : Source) (x : Slot) (xs : List Entry) (p q : Page)
    (k l r : Bytes) (large : divide a.c xs) :
    after a x (answer x p q k) (split a x xs p q k l r) := by
  unfold split
  dsimp only
  simp only [List.append_assoc]
  refine .call rfl (.yes rfl large (.call rfl (.jump rfl (.jump rfl (.jump rfl
    (.jump rfl (.call rfl
    (.trim [1, 2, 5, 13, 19, 20, 475, 476, 477, 487] ?_))))))))
  have tail := release a x p q k l r
  unfold guards at tail
  simp only [List.append_assoc] at tail
  exact tail

end TreeFlow.Rebuild
