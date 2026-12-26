-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TailSpec

namespace TreeFlow.Packing
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

variable {c : Config} {all xs a : List Entry} {i n : Nat} {out : Data}
  {rest : List Event}

theorem rangeCount {α} (start : Nat) (l : List (List α)) :
    (ranges start l).length = l.length := by
  induction l generalizing start with
  | nil => rfl
  | cons a l ih => rw [ranges, List.length_cons, ih, List.length_cons]

theorem rangeApp {α} (start : Nat) (l r : List (List α)) :
    ranges start (l ++ r) = ranges start l ++ ranges (start + l.flatten.length) r := by
  induction l generalizing start with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append, ranges, ih, ranges, List.cons_append,
      List.flatten_cons, List.length_append, Nat.add_assoc]

theorem payloadCons (x : Entry) (xs : List Entry) :
    payload (x :: xs) = bytes x + payload xs := by
  unfold payload bytes
  simp only [List.map_cons, List.flatten_cons, List.length_append]
  rw [Nat.add_assoc, Nat.add_left_comm _ x.2.length, ← Nat.add_assoc]

def charging (c : Config) (all : List Entry) (rs : List Data)
    (start stop : Nat) (out : Data) (i n : Nat) :=
  Run body_117 out 12 (Dispatch.pack
    [(1, helper c), (3, width c.keyWidth), (4, width c.valueWidth),
     (5, .word c.pageSize), (7, buffer all), (8, .vector rs),
     (13, absent), (18, .range start stop), (26, .word n),
     (32, .range i stop)])

def charged (c : Config) (all : List Entry) (rs : List Data)
    (start stop : Nat) (out : Data) (s : Prop) :=
  Run body_117 out 23 (Dispatch.pack
    [(1, helper c), (3, width c.keyWidth), (4, width c.valueWidth),
     (5, .word c.pageSize), (7, buffer all), (8, .vector rs),
     (13, absent), (18, .range start stop), (53, .test s)])

theorem charge {rs : List Data} {start stop : Nat} (endAt : i + xs.length = stop)
    (safe : n + payload xs < 2 ^ 64)
    (next : charging c all rs start stop out stop (n + payload xs) rest) :
    charging c all rs start stop out i n (visits all xs i ++ rest) := by
  induction xs generalizing i n with
  | nil =>
    have h : i = stop := endAt
    rw [h]
    exact next
  | cons x xs ih =>
    rw [payloadCons, ← Nat.add_assoc] at safe next
    have more : i + 1 + xs.length = stop := by rw [Nat.add_right_comm]; exact endAt
    have lo : i < stop := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq more)
    have total := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) safe
    have room := Nat.not_le_of_lt total
    have entry := Nat.not_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) total)
    refine .more rfl lo (.jump rfl (.call rfl (.jump rfl (.jump rfl
      (.check rfl entry (.check rfl room (.jump rfl
      (.trim [1, 3, 4, 5, 7, 8, 13, 18, 26, 32] ?_))))))))
    exact ih more safe next

theorem measure {rs : List Data} (xs : List Entry) (safe : payload xs < 2 ^ 64)
    (next : charged c all rs i (i + xs.length) out (sparse c xs) rest) :
    charging c all rs i (i + xs.length) out i 0
      (visits all xs i ++ threshold c xs :: rest) := by
  apply charge rfl (by rw [Nat.zero_add]; exact safe)
  rw [Nat.zero_add]
  have stop := Nat.le_refl (i + xs.length)
  have len := Nat.add_sub_cancel_left i xs.length
  have eq : threshold c xs = Event.call Site.below
      (budget c (i + xs.length - i) (payload xs) ++ [.word c.pageSize])
      (.test (sparse c xs)) := by rw [len]; rfl
  rw [eq]
  refine .stop rfl stop (.jump rfl (.jump rfl (.call rfl
    (.trim [1, 3, 4, 5, 7, 8, 13, 18, 53] ?_))))
  exact next

end TreeFlow.Packing
