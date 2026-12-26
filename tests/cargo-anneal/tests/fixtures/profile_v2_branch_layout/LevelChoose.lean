-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LevelSpec
import SpliceBranches
import BuilderLimit

namespace TreeFlow.Level
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget
open Splice (Arm)
open Packing (ranges)

variable {c : Config} {all xs pre post : List Arm} {x : Arm} {i : Nat}

theorem bound (h : x.k = some x.key) : Bound x := by
  unfold Bound elem
  rw [h]
  exact .jump rfl (.jump rfl (.done rfl rfl))

theorem getRight (live : xs ≠ []) :
    xs.getLast? = some (right xs) := by
  unfold right
  rw [List.getLast?_eq_some_getLast live]
  rfl

theorem toRight (live : xs ≠ []) :
    xs.dropLast ++ [right xs] = xs := by
  unfold right
  rw [List.getLast?_eq_some_getLast live]
  exact List.dropLast_concat_getLast live

theorem plus (xs : List Arm) (x : Arm) :
    bytes (xs ++ [x]) = bytes xs + x.key.length := by
  unfold bytes
  rw [List.map_append, List.flatten_append, List.length_append]
  change _ + (x.key ++ []).length = _
  rw [List.append_nil]

theorem knownAt (h : Inputs c all) (sub : xs.Sublist all) :
    Known xs := fun a mem =>
  h.known a ((SpliceBranches.omitLast sub).subset mem)

theorem request (h : Inputs c all) (sub : (xs ++ [x]).Sublist all)
    (limit : xs.length ≤ 65536) :
    size c xs < 2 ^ 63 := by
  have keys := SpliceBranches.omitLast sub
  rw [List.dropLast_concat] at keys
  have ok : Keys (xs.map Arm.key) :=
    fun k m => h.limits k ((keys.map Arm.key).subset m)
  have room : (xs.map Arm.key).length ≤ 131071 := by
    rw [List.length_map]
    exact Nat.le_trans limit (by decide)
  have amount := BuilderLimit.requests.2 c _ ok room
  unfold BranchBuild.size at amount
  rw [List.length_map] at amount
  exact amount

theorem total (h : Inputs c all) (sub : (xs ++ [x]).Sublist all)
    (live : xs ≠ []) (limit : xs.length ≤ 65536) :
    bytes xs.dropLast + (right xs).key.length < 2 ^ 64 := by
  have sum := Nat.lt_trans (request h sub limit) (by decide : 2 ^ 63 < 2 ^ 64)
  rw [← plus, toRight live]
  exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) sum

theorem previous (eq : all = pre ++ xs ++ post) (live : xs ≠ [])
    (len : pre.length + xs.length = i) :
    (all.map elem)[i - 1]? = some (elem (right xs)) := by
  have pos := List.length_pos_iff.mpr live
  have index : i - 1 = pre.length + (xs.length - 1) := by
    rw [← len, Nat.add_sub_assoc pos]
  rw [List.getElem?_map, index, eq, List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left (Nat.sub_lt pos (Nat.succ_pos _)),
    ← List.getLast?_eq_getElem?, getRight live]
  rfl

end TreeFlow.Level

namespace TreeFlow.Level
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget
open Splice (Arm)
open Packing (ranges)

variable {c : Config} {all xs ys : List Arm} {x : Arm} {i start n : Nat}
  {out : Data} {rest : List Event} {ds : List Data}

def scanLoop (c : Config) (all : List Arm) (ds : List Data) (start i n : Nat)
    (out : Data) :=
  Run body_124 out 8 (Dispatch.pack
    [(1, helper c), (2, vector all), (8, .word c.pageSize), (10, .vector ds),
     (11, .word start), (12, .word n), (18, .range i all.length)])

def choice (c : Config) (all : List Arm) (ds : List Data)
    (start i n keyLen price : Nat) (out : Data) :=
  Run body_124 out 22 (Dispatch.pack
    [(1, helper c), (2, vector all), (8, .word c.pageSize), (10, .vector ds),
     (11, .word start), (12, .word n), (18, .range (i + 1) all.length),
     (26, .word i), (27, .word keyLen),
     (37, .word price), (48, .word (i - start)), (52, .word 65535)])

theorem examine (take : i < all.length) (live : xs ≠ [])
    (prev : (all.map elem)[i - 1]? = some (elem (right xs)))
    (len : start + xs.length = i)
    (sum : bytes xs.dropLast + (right xs).key.length < 2 ^ 64)
    (next : choice c all ds start i (bytes xs.dropLast)
      (right xs).key.length (size c xs) out rest) :
    scanLoop c all ds start i (bytes xs.dropLast) out
      (separator (right xs) :: .call Site.keyWidth [] (width c.keyWidth) ::
        cost c xs :: rest) := by
  have pos : 0 < i := by
    rw [← len]
    exact Nat.lt_of_lt_of_le (List.length_pos_iff.mpr live) (Nat.le_add_left _ _)
  have lo := Nat.not_lt_of_ge pos
  have sub : ¬i < start := Nat.not_lt_of_ge (len ▸ Nat.le_add_right _ _)
  have safe := Nat.not_le_of_lt sum
  have amt : bytes xs.dropLast + (right xs).key.length = bytes xs := by
    rw [← plus, toRight live]
  have diff : i - start = xs.length := by rw [← len, Nat.add_sub_cancel_left]
  unfold cost
  rw [← amt, ← diff]
  refine .more rfl take (.jump rfl (.check rfl lo (.index rfl prev (.call rfl
    (.jump rfl (.check rfl sub (.check rfl safe (.call rfl (.call rfl
    (.check rfl sub (.jump rfl
    (.trim [1, 2, 8, 10, 11, 12, 18, 26, 27, 37, 48, 52] ?_))))))))))))
  exact next

theorem stop (endAt : i = all.length) (room : ds.length < 2 ^ 63)
    (next : ready c all (ds ++ [.range start i]) out rest) :
    scanLoop c all ds start i n out rest := by
  subst i
  rw [← List.length_map (f := elem)] at next
  have last := Nat.le_refl all.length
  refine .stop rfl last (.jump rfl (.jump rfl (.check rfl room
    (.trim [1, 2, 10] ?_))))
  exact next

theorem begin (x : Arm) (enough : 2 ≤ (x :: ys).length)
    (next : scanLoop c (x :: ys) [] 0 1 0 out rest) :
    Trace body_124 (args c (x :: ys))
      (.call Site.pageSize [allocator c] (.word c.pageSize) :: rest) out := by
  unfold scanLoop at next
  rw [← List.length_map (f := elem)] at next
  have many : 2 ≤ ((x :: ys).map elem).length := by rw [List.length_map]; exact enough
  refine .jump rfl (.yes rfl many (.call rfl (.jump rfl (.jump rfl (.jump rfl
    (.jump rfl (.trim [1, 2, 8, 10, 11, 12, 18] ?_)))))))
  exact next

end TreeFlow.Level

namespace TreeFlow.Level
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget
open Splice (Arm)
open Packing (ranges)

variable {c : Config} {all : List Arm} {i start n : Nat} {out : Data}
  {rest : List Event} {ds : List Data} {key price : Nat}

theorem divide (lo : start ≤ i) (two : 2 ≤ i - start)
    (high : c.pageSize < price ∨ 65535 < i - start) (room : ds.length < 2 ^ 63)
    (next : scanLoop c all (ds ++ [.range start i]) i (i + 1) 0 out rest) :
    choice c all ds start i n key price out rest := by
  have lower := Nat.not_lt_of_ge lo
  cases Nat.lt_or_ge c.pageSize price with
  | inl yes =>
    refine .yes rfl yes (.jump rfl (.check rfl lower (.yes rfl two (.check rfl room
      (.jump rfl (.jump rfl (.trim [1, 2, 8, 10, 11, 12, 18] ?_)))))))
    exact next
  | inr fit =>
    have no := Nat.not_lt_of_ge fit
    have count := high.resolve_left no
    refine .no rfl no (.yes rfl count (.check rfl lower (.yes rfl two
      (.check rfl room (.jump rfl (.jump rfl
      (.trim [1, 2, 8, 10, 11, 12, 18] ?_)))))))
    exact next

theorem includeNext (lo : start ≤ i) (sum : n + key < 2 ^ 64)
    (no : ¬(2 ≤ i - start ∧ (c.pageSize < price ∨ 65535 < i - start)))
    (next : scanLoop c all ds start (i + 1) (n + key) out rest) :
    choice c all ds start i n key price out rest := by
  have lower := Nat.not_lt_of_ge lo
  have safe := Nat.not_le_of_lt sum
  cases Nat.lt_or_ge c.pageSize price with
  | inl yes =>
    have one : ¬2 ≤ i - start := fun h => no ⟨h, .inl yes⟩
    refine .yes rfl yes (.jump rfl (.check rfl lower (.no rfl one (.jump rfl
      (.check rfl safe (.jump rfl (.jump rfl
      (.trim [1, 2, 8, 10, 11, 12, 18] ?_))))))))
    exact next
  | inr fit =>
    have small := Nat.not_lt_of_ge fit
    cases Nat.lt_or_ge 65535 (i - start) with
    | inl full =>
      exact False.elim (no ⟨Nat.le_trans (by decide : 2 ≤ 65536) full, .inr full⟩)
    | inr space =>
      have room := Nat.not_lt_of_ge space
      refine .no rfl small (.no rfl room (.check rfl safe (.jump rfl (.jump rfl
        (.trim [1, 2, 8, 10, 11, 12, 18] ?_)))))
      exact next

end TreeFlow.Level
