-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LevelBuildSpec
import LevelChoose
import LeafMore

namespace TreeFlow.Level
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget
open Splice (Arm)
open Packing (ranges)

variable {c : Config} {all : List Arm} {x : Arm} {i start n : Nat} {out : Data}
  {rest : List Event} {ds rs : List Data} {k : Nat} {p : Page}

def loop (c : Config) (all : List Arm) (rs ds : List Data) (k : Nat) (out : Data) :=
  Run body_124 out 68 (Dispatch.pack
    [(1, helper c), (2, vector all), (10, .vector rs),
     (129, .buffer rs.length ds), (137, .range k rs.length)])

def fill (c : Config) (all : List Arm) (rs ds : List Data)
    (k start n i : Nat) (out : Data) :=
  Run body_124 out 78 (Dispatch.pack
    [(1, helper c), (2, vector all), (10, .vector rs),
     (129, .buffer rs.length ds), (137, .range (k + 1) rs.length),
     (145, .range start (start + n)), (150, .word n), (154, branchBuilder),
     (163, .range i n)])

def keys (c : Config) (all : List Arm) (rs ds : List Data)
    (k start n i : Nat) (out : Data) :=
  Run body_124 out 87 (Dispatch.pack
    [(1, helper c), (2, vector all), (10, .vector rs),
     (129, .buffer rs.length ds), (137, .range (k + 1) rs.length),
     (145, .range start (start + n)), (150, .word n), (154, branchBuilder),
     (189, .range i (n - 1))])

theorem initiate (next : loop c all rs [] 0 out rest) :
    prepared c all rs out rest := by
  refine .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 10, 129, 137] ?_)))))
  exact next

theorem endAt (done : rs.length ≤ k) :
    loop c all rs ds k (success (.buffer rs.length ds)) [] := by
  exact .stop rfl done (.jump rfl (.jump rfl (.jump rfl (.done rfl rfl))))

theorem create (take : k < rs.length)
    (get : rs[k]? = some (.range start (start + n)))
    (next : fill c all rs ds k start n 0 out rest) :
    loop c all rs ds k out
      (.call Site.keyWidth [] (width c.keyWidth) :: Branch.create c n :: rest) := by
  have low := Nat.not_lt_of_ge (Nat.le_add_right start n)
  have eq := Nat.add_sub_cancel_left start n
  have charge : Branch.create c n = Branch.create c (start + n - start) :=
    congrArg (Branch.create c) eq.symm
  rw [charge]
  refine .more rfl take (.jump rfl (.index rfl get (.jump rfl (.check rfl low
    (.call rfl (.call rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 10, 129, 137, 145, 150, 154, 163] ?_)))))))))
  unfold fill at next
  generalize h : start + n = stop at next eq ⊢
  rw [← eq] at next
  exact next

theorem toKeys (live : 0 < n)
    (next : keys c all rs ds k start n 0 out rest) :
    fill c all rs ds k start n n out rest := by
  have done := Nat.le_refl n
  have pos := Nat.not_lt_of_ge live
  refine .stop rfl done (.jump rfl (.check rfl pos (.jump rfl (.jump rfl
    (.trim [1, 2, 10, 129, 137, 145, 150, 154, 189] ?_)))))
  exact next

theorem made (room : ds.length < rs.length) (live : 0 < start + n)
    (get : (all.map elem)[start + n - 1]? = some (elem x))
    (next : loop c all rs (ds ++ [elem ⟨p, stale, x.k⟩]) (k + 1) out rest) :
    keys c all rs ds k start n (n - 1) out
      (Branch.build p ++ owned x.k :: rest) := by
  have done := Nat.le_refl (n - 1)
  have low := Nat.not_lt_of_ge live
  cases x with
  | mk q value k =>
    cases k with
    | none =>
      refine .stop rfl done (.jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl
        (.check rfl low (.index rfl get (.call rfl (.check rfl room
        (.jump rfl (.trim [1, 2, 10, 129, 137] ?_)))))))))))
      exact next
    | some =>
      refine .stop rfl done (.jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl
        (.check rfl low (.index rfl get (.call rfl (.check rfl room
        (.jump rfl (.trim [1, 2, 10, 129, 137] ?_)))))))))))
      exact next

end TreeFlow.Level

namespace TreeFlow.Level
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget
open Splice (Arm)
open Packing (ranges)

variable {c : Config} {all xs ys pre : List Arm} {x : Arm} {i : Nat}
  {out : Data} {rest : List Event} {ds : List Data}

theorem scan (h : Inputs c all) (eq : all = pre ++ xs ++ ys)
    (len : pre.length + xs.length = i) (live : xs ≠ [])
    (limit : xs.length ≤ 65536) (done : ds.length ≤ i)
    (next : ready c all
      (ds ++ ranges pre.length (Splice.branches c xs ys)) out rest) :
    scanLoop c all ds pre.length i (bytes xs.dropLast) out (scans c xs ys ++ rest) := by
  induction ys generalizing pre xs i ds with
  | nil =>
    have endAt : i = all.length := by
      rw [eq, List.append_nil, List.length_append, len]
    have room := Nat.lt_of_le_of_lt done (endAt.symm ▸ h.small)
    rw [Splice.branches, ite_eq_right (by intro e; exact live (List.isEmpty_iff.mp e)),
      Packing.ranges, Packing.ranges, len] at next
    exact stop endAt room next
  | cons x ys ih =>
    have take : i < all.length := by
      rw [eq, List.length_append, List.length_append, len, List.length_cons]
      exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    have sub : (xs ++ [x]).Sublist all := by
      rw [eq, List.append_assoc, ← show [x] ++ ys = x :: ys from rfl, ← List.append_assoc xs]
      exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
    have lo : pre.length ≤ i := len ▸ Nat.le_add_right _ _
    have diff : i - pre.length = xs.length := by rw [← len, Nat.add_sub_cancel_left]
    have sum := total h sub live limit
    rw [scans, List.cons_append, List.cons_append, List.cons_append]
    refine examine take live (previous eq live len) len sum ?_
    rw [Splice.branches] at next
    by_cases high : 2 ≤ xs.length ∧ (c.pageSize < size c xs ∨ 65535 < xs.length)
    · rw [ite_eq_left high]
      unfold size bytes at high
      rw [ite_eq_left high, Packing.ranges] at next
      have room := Nat.lt_of_le_of_lt done (Nat.lt_trans take h.small)
      refine divide lo (diff.symm ▸ high.1) (by rw [diff]; exact high.2) room ?_
      have same : all = (pre ++ xs) ++ [x] ++ ys := by rw [List.append_assoc]; exact eq
      have length : (pre ++ xs).length + [x].length = i + 1 := by
        rw [List.length_append, len]; rfl
      have longer : (ds ++ [Data.range pre.length i]).length ≤ i + 1 := by
        rw [List.length_append]; exact Nat.succ_le_succ done
      have s := ih same length (List.cons_ne_nil _ _) (by decide : 1 ≤ 65536) longer
      rw [List.length_append, len, List.append_assoc] at s
      rw [len] at next
      exact s next
    · rw [ite_eq_right high]
      unfold size bytes at high
      rw [ite_eq_right high] at next
      refine includeNext lo sum (by rw [diff]; exact high) ?_
      have same : all = pre ++ (xs ++ [x]) ++ ys := by
        rw [List.append_assoc, List.append_assoc xs, ← List.append_assoc]
        exact eq
      have length : pre.length + (xs ++ [x]).length = i + 1 := by
        rw [List.length_append, ← Nat.add_assoc, len]; rfl
      have space : xs.length ≤ 65535 := Nat.le_of_not_lt (fun full =>
        high ⟨Nat.le_trans (by decide : 2 ≤ 65536) full, .inr full⟩)
      have room : (xs ++ [x]).length ≤ 65536 := by
        rw [List.length_append]; exact Nat.succ_le_succ space
      have nonempty : xs ++ [x] ≠ [] := by
        apply List.length_pos_iff.mp
        rw [List.length_append]; exact Nat.succ_pos _
      have s := ih same length nonempty room (Nat.le_succ_of_le done) next
      rw [List.dropLast_concat] at s
      rw [← plus, toRight live]
      exact s

theorem scanPlan (h : Inputs c all) (next : ready c all
    (ranges 0 (Splice.branches c [] all)) out rest) :
    Trace body_124 (args c all) (inspect c all ++ rest) out := by
  cases all with
  | nil => exact False.elim (Nat.not_lt_of_ge h.many (by decide : 0 < 2))
  | cons x xs =>
    refine begin x h.many ?_
    rw [Splice.branches, ite_eq_right (fun bad => Nat.not_lt_of_ge bad.1
      (by decide : 0 < 2))] at next
    exact scan (pre := []) (xs := [x]) (ys := xs) h rfl rfl
      (List.cons_ne_nil _ _) (by decide : 1 ≤ 65536) (Nat.zero_le _) next

end TreeFlow.Level

namespace TreeFlow.Level
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget
open Splice (Arm)
open Packing (ranges)

variable {c : Config} {all xs pre post : List Arm} {x y : Arm}
  {i j start n : Nat} {out : Data} {rest : List Event} {ds rs : List Data}
  {k : Nat}

def Here (all xs : List Arm) (start i : Nat) :=
  ∀ j x, xs[j]? = some x → all[start + (i + j)]? = some x

theorem nextAt (locate : Here all (x :: xs) start i) :
    Here all xs start (i + 1) := by
  intro j y get
  rw [Nat.add_right_comm i]
  have atNext := locate (j + 1) y get
  rw [← Nat.add_assoc i] at atNext
  exact atNext

theorem entryAt (eq : all = pre ++ xs ++ post) :
    Here all xs pre.length 0 := by
  intro j x get
  rw [Nat.zero_add, eq, List.append_assoc, List.getElem?_append_right
    (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1, get]

theorem addChildren (small : all.length < 2 ^ 63)
    (locate : Here all xs start i) (len : i + xs.length = n)
    (next : fill c all rs ds k start n n out rest) :
    fill c all rs ds k start n i out (xs.map enqueue ++ rest) := by
  induction xs generalizing i with
  | nil =>
    have stop : i = n := len
    rw [stop]
    exact next
  | cons x xs ih =>
    have pos := locate 0 x rfl
    have index : start + i < all.length := (List.getElem?_eq_some_iff.mp pos).1
    have low := Nat.not_le_of_lt (Nat.lt_trans index (Nat.lt_trans small
      (by decide : 2 ^ 63 < 2 ^ 64)))
    have get : (all.map elem)[start + i]? = some (elem x) := by
      rw [List.getElem?_map, show all[start + i]? = some x from pos]; rfl
    have rem : i + 1 + xs.length = n := by rw [Nat.add_right_comm]; exact len
    have more : i < n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq rem)
    refine .more rfl more (.jump rfl (.check rfl low (.index rfl get (.call rfl
      (.jump rfl (.trim [1, 2, 10, 129, 137, 145, 150, 154, 163] ?_))))))
    exact ih (nextAt locate) rem

theorem addKeys (small : all.length < 2 ^ 63)
    (locate : Here all xs start i) (len : i + xs.length = (n - 1))
    (next : keys c all rs ds k start n (n - 1) out rest) :
    keys c all rs ds k start n i out (giveKeys xs ++ rest) := by
  induction xs generalizing i with
  | nil =>
    have stop : i = (n - 1) := len
    rw [stop]
    exact next
  | cons x xs ih =>
    have pos := locate 0 x rfl
    have index : start + i < all.length := (List.getElem?_eq_some_iff.mp pos).1
    have low := Nat.not_le_of_lt (Nat.lt_trans index (Nat.lt_trans small
      (by decide : 2 ^ 63 < 2 ^ 64)))
    have get : (all.map elem)[start + i]? = some (elem x) := by
      rw [List.getElem?_map, show all[start + i]? = some x from pos]; rfl
    have rem : i + 1 + xs.length = (n - 1) := by rw [Nat.add_right_comm]; exact len
    have more : i < (n - 1) := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq rem)
    refine .more rfl more (.jump rfl (.check rfl low (.index rfl get (.call rfl
      (.call rfl (.jump rfl
      (.trim [1, 2, 10, 129, 137, 145, 150, 154, 189] ?_)))))))
    exact ih (nextAt locate) rem

end TreeFlow.Level
