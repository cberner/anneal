-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GreedySpec
import BuilderLimit
import GreedyFill

namespace TreeFlow.Packing
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

variable {c : Config} {all xs : List Entry} {x : Entry} {i start : Nat}
  {done : List Data}

theorem expanded (xs : List Entry) (x : Entry) :
    payload (xs ++ [x]) = payload xs + bytes x := by
  unfold payload bytes
  simp only [List.map_append, List.map_cons, List.map_nil,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append]
  rw [Nat.add_assoc, Nat.add_left_comm x.1.length, ← Nat.add_assoc]

theorem sumBound (c : Config) (ok : Pairs xs) (count : xs.length ≤ 65535)
    (len : bytes x ≤ storedLimit) : payload xs + bytes x < 2 ^ 64 := by
  have many := BuilderLimit.requests.1 c xs ok (Nat.le_trans count (by decide))
  have small : payload xs < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) many
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt small) len) (by decide)

def Loop (c : Config) (all : List Entry) (state : List Data)
    (start i size : Nat) (out : List Data) :=
  Run body_118 (.vector out) 4 (Dispatch.pack
    [(1, buffer all), (2, width c.keyWidth), (3, width c.valueWidth),
     (4, .word c.pageSize), (5, .vector state), (6, .word start),
     (7, .word i), (8, .word size), (14, .range i all.length)])

def stepAt (c : Config) (all : List Entry) (done : List Data)
    (start i size pair : Nat) (out : List Data) (required : Prop) :=
  Run body_118 (.vector out) 16 (Dispatch.pack
    [(1, buffer all), (2, width c.keyWidth), (3, width c.valueWidth),
     (4, .word c.pageSize), (5, .vector done), (6, .word start),
     (7, .word i), (8, .word size), (14, .range (i + 1) all.length),
     (28, .word pair), (35, .test required)])

theorem endLoop (stop : i = all.length) (room : done.length < 2 ^ 63)
    (len : start + xs.length = i) :
    Loop c all done start i (payload xs)
      (done ++ ranges start (single xs)) [] := by
  have last := Nat.le_of_eq stop.symm
  cases xs with
  | nil =>
    have no : ¬start < i := Nat.not_lt_of_ge (Nat.le_of_eq len.symm)
    rw [show single ([] : List Entry) = [] from rfl, ranges, List.append_nil]
    exact .stop rfl last (.jump rfl (.no rfl no (.jump rfl (.done rfl rfl))))
  | cons x xs =>
    have yes : start < i := by
      rw [← len, List.length_cons]
      exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    change Loop c _ _ _ _ _
      (done ++ [.range start (start + (x :: xs).length)]) []
    rw [len]
    exact .stop rfl last (.jump rfl (.yes rfl yes (.check rfl room
      (.jump rfl (.done rfl rfl)))))

variable {out : List Data} {rest : List Event} {required : Prop}

theorem probe (take : i < all.length) (small : all.length < 2 ^ 63)
    (len : start + xs.length = i) (row : bytes x ≤ storedLimit)
    (total : payload xs + bytes x < 2 ^ 64)
    (next : stepAt c all done start i (payload xs) (bytes x) out required rest) :
    Loop c all done start i (payload xs) out
      (fetch all i x :: test c (xs ++ [x]).length (payload (xs ++ [x]))
        required :: rest) := by
  have safe := Nat.not_le_of_lt (Nat.lt_of_le_of_lt row (by decide : storedLimit < 2 ^ 64))
  have room := Nat.not_le_of_lt total
  have lower : start ≤ i := len ▸ Nat.le_add_right _ _
  have sub := Nat.not_lt_of_ge lower
  have more : i - start + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.succ_le_succ (Nat.sub_le _ _)) take)
    (Nat.lt_trans small (by decide))
  have add := Nat.not_le_of_lt more
  have count : xs.length = i - start := by rw [← len, Nat.add_sub_cancel_left]
  rw [List.length_append, count, expanded]
  refine .more rfl take (.jump rfl (.call rfl (.jump rfl (.jump rfl
    (.check rfl safe (.check rfl sub (.check rfl add (.check rfl room
    (.call rfl (.trim [1, 2, 3, 4, 5, 6, 7, 8, 14, 28, 35] ?_))))))))))
  exact next

theorem cut (yes : required) (pair : bytes x ≤ storedLimit) (room : done.length < 2 ^ 63)
    (more : i + 1 < 2 ^ 64)
    (next : Loop c all (done ++ [.range start i]) i (i + 1) (payload [x])
      out rest) :
    stepAt c all done start i (payload xs) (bytes x) out required rest := by
  have ok : bytes x < 2 ^ 64 := Nat.lt_of_le_of_lt pair (by decide)
  have low := Nat.not_le_of_lt (show 0 + bytes x < 2 ^ 64 by rw [Nat.zero_add]; exact ok)
  have add := Nat.not_le_of_lt more
  have eq : payload [x] = 0 + bytes x := by
    have h := expanded [] x
    exact h
  rw [eq] at next
  refine .yes rfl yes (.check rfl room (.jump rfl (.check rfl low (.check rfl add
    (.jump rfl (.trim [1, 2, 3, 4, 5, 6, 7, 8, 14] ?_))))))
  exact next

theorem keep (no : ¬required) (more : i + 1 < 2 ^ 64)
    (total : payload xs + bytes x < 2 ^ 64)
    (next : Loop c all done start (i + 1) (payload (xs ++ [x])) out rest) :
    stepAt c all done start i (payload xs) (bytes x) out required rest := by
  have room := Nat.not_le_of_lt total
  have add := Nat.not_le_of_lt more
  rw [expanded] at next
  refine .no rfl no (.jump rfl (.check rfl room (.check rfl add (.jump rfl
    (.trim [1, 2, 3, 4, 5, 6, 7, 8, 14] ?_)))))
  exact next

end TreeFlow.Packing

namespace TreeFlow.Packing
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

variable {c : Config} {all xs ys : List Entry} {x : Entry} {i start : Nat}
  {done : List Data}

theorem planLoop (small : all.length < 2 ^ 63) (bound : done.length ≤ i)
    (len : start + xs.length = i) (depth : i + ys.length = all.length)
    (cnt : xs.length ≤ 65535) (ok : Pairs xs) (pairs : Pairs ys) :
    Loop c all done start i (payload xs)
      (done ++ ranges start (Splice.leaves c xs ys)) (scan c all xs ys i) := by
  induction ys generalizing start xs i done with
  | nil =>
    rw [scan, Splice.leaves]
    exact endLoop depth (Nat.lt_of_le_of_lt bound (Nat.lt_of_le_of_lt (Nat.le_of_eq depth) small)) len
  | cons x ys ih =>
    have row := pairs x (.head _)
    have rest : Pairs ys := fun y mem => pairs y (.tail _ mem)
    have total := sumBound c ok cnt row
    have rem : i + 1 + ys.length = all.length := by rw [Nat.add_right_comm]; exact depth
    have take : i < all.length := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq rem)
    have room := Nat.lt_of_le_of_lt bound (Nat.lt_trans take small)
    have more : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt take (Nat.lt_trans small (by decide))
    rw [scan, Splice.leaves]
    refine probe take small len row total ?_
    by_cases needs : 1 < (xs ++ [x]).length ∧
        (c.pageSize < leafSize c (xs ++ [x]) ∨ 65535 < (xs ++ [x]).length)
    · rw [ite_eq_left needs, ite_eq_left needs, ranges, len]
      refine cut needs row room more ?_
      have one : Pairs [x] := by
        intro y mem
        rw [List.mem_singleton.mp mem]
        exact row
      have longer : (done ++ [Data.range start i]).length ≤ i + 1 := by
        rw [List.length_append]
        exact Nat.succ_le_succ bound
      have h := ih longer rfl rem (show [x].length ≤ 65535 from (by decide : 1 ≤ 65535)) one rest
      rw [List.append_assoc] at h
      exact h
    · rw [ite_eq_right needs, ite_eq_right needs]
      refine keep needs more total ?_
      have bigger : Pairs (xs ++ [x]) := by
        intro y mem
        cases List.mem_append.mp mem with
        | inl m => exact ok y m
        | inr m => rw [List.mem_singleton.mp m]; exact row
      have limit : (xs ++ [x]).length ≤ 65535 :=
        Nat.le_of_not_lt fun high => needs
          ⟨Nat.lt_trans (by decide : 1 < 65535) high, Or.inr high⟩
      have length : start + (xs ++ [x]).length = i + 1 := by
        rw [List.length_append, ← Nat.add_assoc, len]
        rfl
      exact ih (Nat.le_succ_of_le bound) length rem limit bigger rest

theorem greedy : GreedyLaw := by
  intro c xs inputs
  constructor
  · refine .jump rfl (.call rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 3, 4, 5, 6, 7, 8, 14] ?_))))
    exact planLoop (xs := []) (done := []) (start := 0) (i := 0) inputs.1
      (Nat.le_refl _) rfl (Nat.zero_add _) (by decide) (fun _ m => nomatch m)
      inputs.2.1
  · intro before chunk rest h
    rw [h]
    exact ⟨fill _ _ _ _, slice before chunk rest⟩

end TreeFlow.Packing
