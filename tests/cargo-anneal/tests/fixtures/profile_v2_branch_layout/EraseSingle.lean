-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EraseReads

namespace EraseRoute.Single
open Spec Dispatch LeafErase RemoveTail

structure Bounds (a : Plan) : Prop where
  hit : a.i < a.n
  count : a.n < 65536
  more : 1 < a.n
  key : a.row.key.start ≤ a.row.key.stop
  val : a.row.value.start ≤ a.row.value.stop
  total : last a < 2 ^ 63

def cursor (a : Plan) (page : Bytes) (suffix : Bool) (j : Nat) :=
  if suffix then pack ((98, Data.range j a.n) :: saved a page)
  else pack ((51, Data.range j a.i) :: saved a page)

theorem endLoop (a : Plan) (page : Bytes) (ok : Bounds a)
    (len j : Nat) (eq : j + len = a.n) :
    Reach a page 49 (cursor a page true j)
      (updates (arg a.c page) (middle a) (last a) j len) := by
  induction len generalizing j with
  | zero =>
    refine .stop rfl (Nat.le_of_eq eq.symm) (.jump rfl (.cut ?_))
    exact ⟨rfl, _, _, rfl, rfl, rfl⟩
  | succ len ih =>
    have more : j < a.n := by
      rw [← eq]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have next : j + 1 + len = a.n := by
      rw [Nat.add_right_comm]
      exact eq
    have mid : middle a < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ok.total
    have ptr : first a < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) mid
    have key := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) mid
    have val := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) ok.total
    have sum := Nat.not_le_of_gt (Nat.lt_trans ptr (by decide : 2 ^ 63 < 2 ^ 64))
    have one := negated mid
    have two := negated ok.total
    have e : -Int.ofNat (middle a) =
        -Int.ofNat (first a) - Int.ofNat a.row.key.len := (negative _ _).symm
    have f : -Int.ofNat (last a) =
        -Int.ofNat (middle a) - Int.ofNat a.row.value.len := (negative _ _).symm
    rw [e] at one
    rw [f, e] at two
    rw [updates, writeEnd, writeEnd, f, e]
    refine .more rfl more (.jump rfl (.check rfl sum (.check rfl ptr ?_)))
    refine .jump rfl (.check rfl (notMin _) (.check rfl (Nat.not_lt_of_ge ok.key) ?_))
    refine .check rfl key (.jump rfl (.check rfl (fun bad => bad one) (.call rfl ?_)))
    refine .trim [105, 106, 98, 1, 2, 7, 18, 22, 26, 30, 34, 41, 44] ?_
    change Reach a page 61 (pack ((105, Data.word j) ::
      (106, .signed (-Int.ofNat (first a) - Int.ofNat a.row.key.len)) ::
      (98, .range (j + 1) a.n) :: saved a page)) _
    refine .check rfl (Nat.not_lt_of_ge ok.val) (.check rfl val (.jump rfl ?_))
    refine .check rfl (fun bad => bad two) (.call rfl (.jump rfl ?_))
    exact .trim [98, 1, 2, 7, 18, 22, 26, 30, 34, 41, 44] (ih (j + 1) next)

theorem startLoop (a : Plan) (page : Bytes) (ok : Bounds a)
    (len j : Nat) (eq : j + len = a.i) :
    Reach a page 28 (cursor a page false j)
      (updates (arg a.c page) (first a) (middle a) j len ++ back a page) := by
  induction len generalizing j with
  | zero =>
    have add := Nat.not_le_of_gt (Nat.lt_trans (Nat.lt_of_le_of_lt ok.hit ok.count)
      (by decide : 65536 < 2 ^ 64))
    refine .stop rfl (Nat.le_of_eq eq.symm) (.jump rfl (.check rfl add ?_))
    exact .jump rfl (.jump rfl (.trim [98, 1, 2, 7, 18, 22, 26, 30, 34, 41, 44]
      (endLoop a page ok _ (a.i + 1) (Nat.add_sub_of_le ok.hit))))
  | succ len ih =>
    have more : j < a.i := by
      rw [← eq]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have next : j + 1 + len = a.i := by
      rw [Nat.add_right_comm]
      exact eq
    have mid : middle a < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ok.total
    have ptr : first a < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) mid
    have key := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) mid
    have sum := Nat.not_le_of_gt (Nat.lt_trans ptr (by decide : 2 ^ 63 < 2 ^ 64))
    have one := negated mid
    have e : -Int.ofNat (middle a) =
        -Int.ofNat (first a) - Int.ofNat a.row.key.len := (negative _ _).symm
    rw [e] at one
    rw [updates, writeEnd, writeEnd, e]
    refine .more rfl more (.jump rfl (.check rfl sum (.check rfl ptr ?_)))
    refine .jump rfl (.check rfl (notMin _) (.call rfl ?_))
    refine .trim [59, 51, 1, 2, 7, 18, 22, 26, 30, 34, 41, 44] ?_
    change Reach a page 37 (pack ((59, Data.word j) ::
      (51, .range (j + 1) a.i) :: saved a page)) _
    refine .check rfl sum (.check rfl ptr (.jump rfl (.check rfl (notMin _) ?_)))
    refine .check rfl (Nat.not_lt_of_ge ok.key) (.check rfl key (.jump rfl ?_))
    refine .check rfl (fun bad => bad one) (.call rfl (.jump rfl ?_))
    exact .trim [51, 1, 2, 7, 18, 22, 26, 30, 34, 41, 44] (ih (j + 1) next)

theorem widths (a : Plan) (page : Bytes) (ok : Bounds a) :
    Reach a page 18 (pack (slots a page))
      (updates (arg a.c page) (first a) (middle a) 0 a.i ++ back a page) := by
  have rest := startLoop a page ok a.i 0 (Nat.zero_add _)
  cases a with
  | mk c n limit d =>
    cases c with
    | mk size kw vw lt =>
      cases kw <;> cases vw <;>
        refine .jump rfl (.jump rfl (.jump rfl (.jump rfl ?_)))
      all_goals refine .jump rfl (.jump rfl (.jump rfl (.jump rfl ?_)))
      all_goals exact .trim [51, 1, 2, 7, 18, 22, 26, 30, 34, 41, 44] rest

theorem removing (a : Plan) (page : Bytes) (ok : Bounds a) : Removing a page := by
  have sub := Nat.not_lt_of_ge (Nat.le_of_lt ok.more)
  refine .call rfl (.call rfl (.yes rfl ok.hit (.yes rfl ok.more ?_)))
  refine .call rfl (.jump rfl (.call rfl (.jump rfl ?_)))
  refine .call rfl (.jump rfl (.call rfl (.jump rfl ?_)))
  refine .call rfl (.check rfl sub (.call rfl (.jump rfl ?_)))
  exact .trim [1, 2, 7, 18, 22, 26, 30, 34] (widths a page ok)

theorem law : Law := by
  intro c s p xs page i h hp small more hit d
  have safe : Safe true c xs.length (leafSize c xs) [d] page :=
    (erase true h hp (legal_single hit)).1
  have fit := Nat.lt_of_le_of_lt (safe.shift_bound (Nat.le_refl _)) small
  rw [List.length_singleton, ptrBytes, Nat.mul_one] at fit
  exact removing _ page ⟨hit, h.2.1, more, bytePos_mono _ _ (Nat.le_succ i),
    bytePos_mono _ _ (Nat.le_succ i), fit⟩

end EraseRoute.Single
