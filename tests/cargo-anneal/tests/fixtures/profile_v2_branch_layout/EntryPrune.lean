-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryPruneSpec
import EntryFinalize
import Init.Data.List.Nat.TakeDrop
import Init.Data.List.Lemmas

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget

theorem readers : Readers WordProgram.program ∧ Readers ByteProgram.program :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

def live (p : Parent) (arg : Data) :=
  [(1, helper p.c), (2, p.a.old), (3, .word p.i), (4, arg),
   (5, num p.parent), (32, p.a.rd), (36, branchBuilder)]

theorem enter (b : Bool) (p : Parent) (tag : Nat) (args : List Data)
    {next : Resume.Next}
    (go : next 19 (Dispatch.pack (live p (.tagged (tag + 1) args)))) :
    Started b p (.tagged (tag + 1) args) next := by
  cases b <;> refine .call rfl (.jump rfl (.call rfl (.call rfl
    (.cut ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩))))
  all_goals
    refine .call rfl (.call rfl (.call rfl
      (.trim [1, 2, 3, 4, 5, 32, 36] (.cut ?_))))
    exact go

private def keysAt (b : Bool) (p : Parent) (out : Data) (i : Nat) :=
  Run (repair b) (success out) 48
    (Dispatch.pack (live p gone ++ [(94, .range i p.endKey)]))

private theorem keyLoop (b : Bool) (p : Parent) (out : Data) (i : Nat)
    (ks : List Bytes) (len : i + ks.length = p.endKey) :
    keysAt b p out i (keys p i ks ++ (finish p out ++ retire p)) := by
  induction ks generalizing i with
  | nil =>
    have stop := Nat.le_of_eq len.symm
    cases b <;> exact .stop rfl stop (.jump rfl (.call rfl (.call rfl
      (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (.call rfl
      (.jump rfl (.done rfl rfl)))))))))))
  | cons k ks ih =>
    have next : i + 1 + ks.length = p.endKey := by
      rw [Nat.add_right_comm]
      exact len
    have more := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_of_eq next))
    have tail := ih _ next
    unfold keys
    rw [exceptAt]
    by_cases skip : i = p.i
    · rw [ite_eq_left skip]
      cases b <;> refine .more rfl more (.jump rfl (.yes rfl skip (.jump rfl
        (.trim [1, 2, 3, 4, 5, 32, 36, 94] ?_))))
      all_goals exact tail
    rw [ite_eq_right skip, List.flatten_cons]
    cases b <;> refine .more rfl more (.jump rfl (.no rfl skip
      (.call rfl (.jump rfl (.call rfl (.jump rfl
      (.trim [1, 2, 3, 4, 5, 32, 36, 94] ?_)))))))
    all_goals exact tail

private noncomputable def rest (p : Parent) (out : Data) :=
  count p.a :: count p.a :: (keys p 0 p.kept ++ (finish p out ++ retire p))

private theorem range (b : Bool) (p : Parent) (out : Data) (valid : p.Valid) :
    Run (repair b) (success out) 30 (Dispatch.pack (live p gone)) (rest p out) := by
  have bound := valid.2.2.1
  have one := Nat.not_lt_of_ge (Nat.le_trans (show 1 ≤ 2 by decide) bound)
  have two := Nat.not_lt_of_ge bound
  have size : p.kept.length = p.endKey := by
    rw [Parent.kept, List.length_take, Nat.min_eq_left]
    have eq := valid.2.2.2.1
    unfold Parent.endKey
    rw [eq]
    split
    · exact Nat.sub_le p.a.ks.length 1
    · exact Nat.le_refl _
  have tail := keyLoop b p out 0 p.kept ((Nat.zero_add _).trans size)
  unfold keysAt Parent.endKey at tail
  by_cases last : p.i = p.n - 1
  · rw [ite_eq_left last] at tail
    cases b <;> refine .call rfl (.check rfl one (.yes rfl last
      (.call rfl (.check rfl two (.jump rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 3, 4, 5, 32, 36, 94] ?_))))))))
    all_goals exact tail
  rw [ite_eq_right last] at tail
  cases b <;> refine .call rfl (.check rfl one (.no rfl last
    (.call rfl (.check rfl one (.jump rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 3, 4, 5, 32, 36, 94] ?_))))))))
  all_goals exact tail

private def childAt (b : Bool) (p : Parent) (out : Data) (i : Nat) :=
  Run (repair b) (success out) 27
    (Dispatch.pack (live p gone ++ [(53, .range i p.n)]))

private theorem childLoop (b : Bool) (p : Parent) (out : Data) (i : Nat)
    (ps : List Page) (len : i + ps.length = p.n) (valid : p.Valid) :
    childAt b p out i (children p i ps ++ rest p out) := by
  induction ps generalizing i with
  | nil =>
    have stop := Nat.le_of_eq len.symm
    cases b <;> refine .stop rfl stop (.jump rfl
      (.trim [1, 2, 3, 4, 5, 32, 36] ?_))
    · exact range false p out valid
    · exact range true p out valid
  | cons q ps ih =>
    have next : i + 1 + ps.length = p.n := by
      rw [Nat.add_right_comm]
      exact len
    have more := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_of_eq next))
    have tail := ih _ next
    unfold children
    rw [exceptAt]
    by_cases skip : i = p.i
    · rw [ite_eq_left skip]
      cases b <;> refine .more rfl more (.jump rfl (.yes rfl skip
        (.jump rfl (.trim [1, 2, 3, 4, 5, 32, 36, 53] ?_))))
      all_goals exact tail
    rw [ite_eq_right skip, List.flatten_cons]
    cases b <;> refine .more rfl more (.jump rfl (.no rfl skip
      (.call rfl (.jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl
      (.trim [1, 2, 3, 4, 5, 32, 36, 53] ?_)))))))))
    all_goals exact tail

theorem dropped (b : Bool) (p : Parent) {e u ts} (valid : p.Valid)
    (endAt : Finalize p.c e p.without u ts) : Dropped b p u := by
  refine ⟨finished b endAt, enter b p 0 [] ?_⟩
  have tail := childLoop b p u.arg 0 p.a.ps (Nat.zero_add _) valid
  cases b <;> refine .jump rfl (.call rfl (.jump rfl
    (.jump rfl (.trim [1, 2, 3, 4, 5, 32, 36, 53] ?_))))
  all_goals exact tail

end Direct.Repair
