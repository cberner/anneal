-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CursorSpec
import Init.Data.List.Lemmas
import SearchCall

namespace TreeFlow.Driver
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow Repair

variable {c : Config} {hs xs : List Hop} {i n : Nat} {ids : List Nat}
  {res : Data}

theorem positions (hs : List Hop) : indexed hs := by
  constructor
  · rw [saved, List.length_reverse, List.length_map]
  intro i h atI
  have lo := (List.getElem?_eq_some_iff.mp atI).1
  have sum := Nat.sub_add_cancel lo
  have j : hs.length - (i + 1) + i + 1 = (hs.map Hop.entry).length := by
    rw [Nat.add_assoc, sum, List.length_map]
  rw [saved, List.getElem?_reverse' j, List.getElem?_map, atI]
  rfl

def loop (pop : Bool) (c : Config) (hs : List Hop) (i n : Nat)
    (ids : List Nat) (res : Data) :=
  if pop then
    Run body_11 popped 10 (Dispatch.pack
      [(1, helper c), (3, path hs), (5, .word n), (8, res),
       (9, present (guard 10)), (10, guard 11), (27, .range i hs.length)])
  else
    Run body_3 (success unit) 13 (Dispatch.pack
      [(1, helper c), (3, path hs), (4, indices ids), (11, .word n), (14, res),
       (31, .range i hs.length)])

theorem unwind (pop : Bool) (small : hs.length < 2 ^ 64)
    (tags : ∀ h, h ∈ xs → Returned h.after)
    (bound : (if pop then 1 else ids.length) ≤ n)
    (len : i + xs.length = hs.length) (tagged : Returned res) :
    loop pop c hs i n ids res (roll c hs xs i res ++
      [finish c (top xs res) (n - (if pop then 1 else ids.length))]) := by
  induction xs generalizing i res with
  | nil =>
    let ⟨tag, args, same⟩ := tagged
    subst res
    have stop : hs.length ≤ i := Nat.le_of_eq len.symm
    cases pop with
    | false =>
      have count : ¬n < (ids.map Data.word).length := by
        rw [List.length_map]
        exact Nat.not_lt_of_ge bound
      change loop false _ _ _ _ _ _ [finish _ _ (n - ids.length)]
      rw [← List.length_map Data.word (as := ids)]
      exact .stop rfl stop (.jump rfl (.jump rfl (.check rfl count (.call rfl
        (.jump rfl (.done rfl rfl))))))
    | true =>
      have sub := Nat.not_lt_of_ge bound
      exact .stop rfl stop (.jump rfl (.check rfl sub (.call rfl (.jump rfl
        (.jump rfl (.jump rfl (.jump rfl (.done rfl rfl))))))))
  | cons h t ih =>
    let ⟨tag, args, same⟩ := tagged
    subst res
    have next : i + 1 + t.length = hs.length := by
      rw [Nat.add_right_comm]
      exact len
    have more : i < hs.length :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq next)
    have grow := Nat.not_le_of_lt (Nat.lt_of_le_of_lt more small)
    have sub := Nat.not_lt_of_ge more
    have rest := ih (fun y mem => tags y (.tail _ mem)) next (tags h (.head _))
    cases pop with
    | false =>
      refine .more rfl more (.jump rfl (.call rfl (.check rfl grow (.check rfl sub
        (.call rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
        (.trim [1, 3, 4, 11, 14, 31] ?_)))))))))))
      exact rest
    | true =>
      refine .more rfl more (.jump rfl (.call rfl (.check rfl grow (.check rfl sub
        (.call rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
        (.trim [1, 3, 5, 8, 9, 10, 27] ?_)))))))))))
      exact rest

end TreeFlow.Driver
