-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertRouteSpec
import LeafEditProofs

namespace InsertRoute.Args
open Spec Dispatch LeafEdit EditRoute

def cursor (a : Args) (back : Bool) (j : Nat) :=
  if back then pack ((161, Data.range j a.n) :: a.saved)
  else pack ((124, Data.range j a.i) :: a.saved)

theorem second (a : Args) (bound : a.growth < 2 ^ 63)
    (len j : Nat) (last : j + len = a.n) :
    a.Reach 78 (a.cursor true j) (a.shifts a.between a.growth j len) := by
  induction len generalizing j with
  | zero =>
    have stop : a.n ≤ j := Nat.le_of_eq last.symm
    refine .stop rfl stop (.jump rfl (.cut ?_))
    exact ⟨rfl, _, _, rfl, rfl, rfl⟩
  | succ len ih =>
    have more : j < a.n := by
      rw [← last]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have next : j + 1 + len = a.n := by
      rw [Nat.add_right_comm]
      exact last
    have mid : a.between < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound
    have val : a.v.length < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound
    have plus := Nat.lt_trans mid (by decide : 2 ^ 63 < 2 ^ 64)
    have slots : ¬2 ^ 64 ≤ extra a.c :=
      Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) plus)
    have sum : representable (Int.ofNat a.between + Int.ofNat a.v.length) := by
      exact ⟨Int.le_trans (by decide : -(2 ^ 63 : Int) ≤ 0)
        (Int.natCast_nonneg _), Int.ofNat_lt.mpr bound⟩
    refine .more rfl more (.jump rfl (.check rfl slots (.jump rfl ?_)))
    refine .check rfl (Nat.not_le_of_gt plus) (.check rfl mid (.jump rfl ?_))
    refine .call rfl (.jump rfl (.check rfl val (.jump rfl ?_)))
    refine .check rfl (fun bad => bad sum) (.call rfl (.jump rfl ?_))
    exact .trim [161, 1, 2, 3, 4, 88, 90, 97, 104, 109, 114, 117]
      (ih (j + 1) next)

theorem first (a : Args) (bound : a.growth < 2 ^ 63)
    (hit : a.i ≤ a.n) (len j : Nat) (last : j + len = a.i) :
    a.Reach 62 (a.cursor false j)
      (a.shifts (extra a.c) a.between j len ++ a.suffix) := by
  induction len generalizing j with
  | zero =>
    have stop : a.i ≤ j := Nat.le_of_eq last.symm
    refine .stop rfl stop (.jump rfl (.jump rfl (.jump rfl ?_)))
    exact .trim [161, 1, 2, 3, 4, 88, 90, 97, 104, 109, 114, 117]
      (second a bound _ a.i (Nat.add_sub_of_le hit))
  | succ len ih =>
    have more : j < a.i := by
      rw [← last]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have next : j + 1 + len = a.i := by
      rw [Nat.add_right_comm]
      exact last
    have mid : a.between < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound
    have ext : extra a.c < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) mid
    have slots := Nat.not_le_of_gt (Nat.lt_trans ext (by decide : 2 ^ 63 < 2 ^ 64))
    have plus := Nat.not_le_of_gt (Nat.lt_trans mid (by decide : 2 ^ 63 < 2 ^ 64))
    refine .more rfl more (.jump rfl (.check rfl slots (.check rfl ext ?_)))
    refine .jump rfl (.call rfl (.check rfl slots (.jump rfl ?_)))
    refine .check rfl plus (.check rfl mid (.jump rfl (.call rfl (.jump rfl ?_))))
    exact .trim [124, 1, 2, 3, 4, 88, 90, 97, 104, 109, 114, 117]
      (ih (j + 1) next)

theorem widths (a : Args) (hk : accepts a.c.keyWidth a.k)
    (hv : accepts a.c.valueWidth a.v) (es : List Dispatch.Event)
    (rest : a.Reach 12 (pack a.start) es) :
    a.Reach 0 (init a.inputs) es := by
  have values : a.Reach 6 (pack a.start) es := by
    cases a with
    | mk c page i k v =>
      cases c with
      | mk size kw vw lt =>
        cases vw with
        | none => exact .jump rfl (.jump rfl (.trim [1, 2, 3, 4] rest))
        | some w =>
          exact .jump rfl (.jump rfl (.yes rfl (hv w rfl).symm
            (.jump rfl (.trim [1, 2, 3, 4] rest))))
  cases a with
  | mk c page i k v =>
    cases c with
    | mk size kw vw lt =>
      cases kw with
      | none => exact .jump rfl (.jump rfl (.trim [1, 2, 3, 4] values))
      | some w =>
        exact .jump rfl (.jump rfl (.yes rfl (hk w rfl).symm
          (.jump rfl (.trim [1, 2, 3, 4] values))))

theorem slots (a : Args) (bound : a.growth < 2 ^ 63) (hit : a.i ≤ a.n) :
    a.Reach 52 (pack a.ends)
      (a.shifts (extra a.c) a.between 0 a.i ++ a.suffix) := by
  have rest := first a bound hit a.i 0 (Nat.zero_add _)
  cases a with
  | mk c page i k v =>
    cases c with
    | mk size kw vw lt =>
      cases kw <;> cases vw <;>
        refine .jump rfl (.jump rfl (.jump rfl (.jump rfl ?_)))
      all_goals refine .jump rfl (.jump rfl (.jump rfl (.jump rfl ?_)))
      all_goals exact .trim [124, 1, 2, 3, 4, 88, 90, 97, 104, 109, 114, 117] rest

def payload (a : Args) (d : Nat) :=
  pack ((56, Data.word d) :: (51, reader a.c a.page) :: a.start)

-- Check each addition, including either optional u32 slot.
theorem growthSteps (a : Args) (pair : Nat)
    (bound : pair + extra a.c < 2 ^ 64) (es : List Dispatch.Event)
    (rest : a.Reach 28 (a.payload (pair + extra a.c)) es) :
    a.Reach 16 (pack ((61, Data.fields [.word pair, .test (2 ^ 64 ≤ pair)]) ::
      (51, reader a.c a.page) :: a.start)) es := by
  have one : pair + slot a.c.keyWidth < 2 ^ 64 := by
    rw [show extra a.c = slot a.c.keyWidth + slot a.c.valueWidth from rfl,
      ← Nat.add_assoc] at bound
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound
  unfold extra at bound rest
  rw [← Nat.add_assoc] at bound rest
  cases a with
  | mk c page i k v =>
    cases c with
    | mk size kw vw lt =>
      cases kw <;> cases vw
      · refine .jump rfl (.jump rfl (.jump rfl (.check rfl (Nat.not_le_of_gt one) ?_)))
        refine .jump rfl (.jump rfl (.jump rfl (.jump rfl ?_)))
        exact .check rfl (Nat.not_le_of_gt bound) (.jump rfl
          (.trim [56, 51, 1, 2, 3, 4] rest))
      · refine .jump rfl (.jump rfl (.jump rfl (.check rfl (Nat.not_le_of_gt one) ?_)))
        exact .jump rfl (.jump rfl (.jump rfl (.jump rfl
          (.trim [56, 51, 1, 2, 3, 4] rest))))
      · refine .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl ?_))))
        exact .jump rfl (.check rfl (Nat.not_le_of_gt bound) (.jump rfl
          (.trim [56, 51, 1, 2, 3, 4] rest)))
      · refine .jump rfl (.jump rfl (.jump rfl (.jump rfl ?_)))
        exact .jump rfl (.jump rfl (.trim [56, 51, 1, 2, 3, 4] rest))

end InsertRoute.Args

namespace InsertRoute
open Spec Dispatch LeafEdit EditRoute

theorem Args.route (a : Args) (small : a.page.length < 2 ^ 63)
    (pos : 0 < a.n) (hit : a.i ≤ a.n) (hk : accepts a.c.keyWidth a.k)
    (hv : accepts a.c.valueWidth a.v)
    (room : total a.c a.page + a.growth ≤ a.page.length) :
    a.Inserting := by
  let used := total a.c a.page
  let pair := a.k.length + a.v.length
  have eq : pair + extra a.c = a.growth := by
    unfold pair growth between
    rw [Nat.add_comm _ (extra a.c), Nat.add_assoc]
  have bound := Nat.lt_of_le_of_lt room small
  have sum : representable (Int.ofNat used + Int.ofNat a.growth) :=
    ⟨Int.le_trans (by decide : -(2 ^ 63 : Int) ≤ 0) (Int.natCast_nonneg _),
      Int.ofNat_lt.mpr bound⟩
  have size := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound
  have grow := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound
  have capacity := Int.ofNat_le.mpr room
  have totalFits : pair + extra a.c < 2 ^ 64 := by
    rw [eq]
    exact Nat.lt_trans grow (by decide)
  have add := Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) totalFits)
  have sub := Nat.not_lt_of_ge pos
  apply widths a hk hv
  refine .call rfl (.jump rfl (.jump rfl (.check rfl add ?_)))
  refine .trim [61, 51, 1, 2, 3, 4] (growthSteps a pair totalFits _ ?_)
  rw [eq]
  refine .check rfl grow (.jump rfl (.call rfl (.check rfl size (.jump rfl ?_))))
  refine .check rfl (fun bad => bad sum) (.jump rfl (.check rfl small ?_))
  refine .jump rfl (.yes rfl capacity (.trim [51, 1, 2, 3, 4] ?_))
  change a.Reach 38 (pack ((51, reader a.c a.page) :: a.start)) _
  refine .call rfl (.call rfl (.check rfl sub (.call rfl (.jump rfl ?_))))
  refine .call rfl (.check rfl sub (.call rfl (.jump rfl ?_)))
  refine .call rfl (.jump rfl (.call rfl (.jump rfl ?_)))
  exact .trim [1, 2, 3, 4, 88, 90, 97, 104, 109] (a.slots grow hit)

theorem insert : InsertRoute.InsertLaw := by
  intro c s p page l r k v h hp small hk hv room
  have n := (positions h hp).1
  apply Args.route _ small _ _ hk hv
  · change total c page + (extra c + k.length + v.length) ≤ page.length
    have space := ((space_law.2 c s p page l r k v h hp).mp room).1.2.1
    rw [(positions h hp).2.1, ← Nat.add_assoc, ← Nat.add_assoc]
    exact space
  · change 0 < count page
    rw [n]
    cases e : l ++ r with
    | nil => exact False.elim (h.1 e)
    | cons x xs => exact Nat.succ_pos _
  · change l.length ≤ count page
    rw [n, List.length_append]
    exact Nat.le_add_right _ _

end InsertRoute
