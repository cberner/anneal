-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditRouteSpec
import LeafEditProofs

namespace EditRoute
open Spec Dispatch LeafEdit

def cursor (c : Config) (page : Bytes) (i : Nat) (v : Bytes) (j : Nat) :=
  pack ((80, Data.range j (count page)) :: saved c page i v)

theorem shiftLoop (nested : Bool) (c : Config) (page : Bytes)
    (i : Nat) (v : Bytes) (n j : Nat) (last : j + n = count page) :
    Before (body nested) 38 7 (saved c page i v) 34 (cursor c page i v j)
      (shifts nested (receiver c page) (delta (old c page i) v.length) j n) := by
  induction n generalizing j with
  | zero =>
    have stop : count page ≤ j := Nat.le_of_eq last.symm
    cases nested <;> refine .stop rfl stop (.jump rfl (.cut ?_))
    all_goals exact ⟨rfl, _, _, rfl, rfl, rfl⟩
  | succ n ih =>
    have more : j < count page := by
      rw [← last]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have next : j + 1 + n = count page := by
      rw [Nat.add_right_comm]
      exact last
    cases nested <;>
      exact .more rfl more (.jump rfl (.call rfl (.jump rfl
        (.trim [80, 1, 2, 3, 31, 33, 39, 46, 52] (ih (j + 1) next)))))

end EditRoute

namespace EditRoute
open Spec Dispatch

theorem wrapper {c : Config} {p : Page} {page v : Bytes} {i : Nat}
    (tag : page[0]? = some 1) (ready : Replacing true c page i v) :
    Wrapped c p page i v := by
  refine ⟨?_, ?_, ?_, ?_, ready⟩
  · exact .call rfl (.call rfl (.call rfl (.done rfl rfl)))
  · exact .call rfl (.done rfl rfl)
  · exact .jump rfl (.done rfl rfl)
  · cases page with
    | nil => contradiction
    | cons x xs =>
      injection tag with eq
      subst x
      exact .check rfl (Nat.succ_pos _) (.yes rfl rfl (.done rfl rfl))

end EditRoute

namespace EditRoute
open Spec Dispatch LeafEdit

theorem withinWord {n : Nat} {x : Int} (bound : n < 2 ^ 63)
    (lo : -Int.ofNat n ≤ x) (hi : x ≤ Int.ofNat n) : representable x := by
  have lt : Int.ofNat n < 2 ^ 63 := Int.ofNat_lt.mpr bound
  exact ⟨Int.le_trans (Int.neg_le_neg (Int.le_of_lt lt)) lo, Int.lt_of_le_of_lt hi lt⟩

theorem start (nested : Bool) (c : Config) (page : Bytes)
    (i : Nat) (v : Bytes) (ok : accepts c.valueWidth v)
    (es : List Dispatch.Event)
    (rest : Before (body nested) 38 7 (saved c page i v) 6
      (pack [(1, receiver c page), (2, .word i), (3, .bytes v)]) es) :
    Before (body nested) 38 7 (saved c page i v) 0
      (init [receiver c page, .word i, .bytes v]) es := by
  cases c with
  | mk size kw vw lt =>
    cases vw with
    | none => cases nested <;> exact .jump rfl (.jump rfl (.trim [1, 2, 3] rest))
    | some w =>
      have eq : w = v.length := (ok w rfl).symm
      cases nested <;>
        exact .jump rfl (.jump rfl (.yes rfl eq (.jump rfl (.trim [1, 2, 3] rest))))

theorem replacing {c : Config} {page v : Bytes} {i : Nat}
    (nested : Bool) (ok : accepts c.valueWidth v)
    (hi : i < count page) (n : count page < 2 ^ 64)
    (lo : valueAt c page i ≤ valueAt c page (i + 1))
    (stop : valueAt c page (i + 1) ≤ total c page)
    (cap : total c page ≤ page.length)
    (small : page.length < 2 ^ 63)
    (room : total c page + v.length ≤ page.length + old c page i) :
    Replacing nested c page i v := by
  have endPos : old c page i ≤ total c page :=
    Nat.le_trans (Nat.sub_le _ _) stop
  let ⟨a, b, _, dl, dh, yl, yh, _⟩ := delta_in_page endPos (Nat.le_refl _) cap room
  have sub := Nat.not_lt_of_ge (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
  have add := Nat.not_le_of_gt (Nat.lt_of_le_of_lt hi n)
  have newOk := Nat.lt_of_le_of_lt b small
  have oldOk := Nat.lt_of_le_of_lt a small
  have usedOk := Nat.lt_of_le_of_lt cap small
  have deltaOk := withinWord small dl dh
  have sumOk := withinWord small
    (Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) yl) yh
  constructor
  · apply start nested c page i v ok
    have endLoop := shiftLoop nested c page i v (count page - i) i
      (Nat.add_sub_cancel' (Nat.le_of_lt hi))
    cases nested <;> refine .call rfl (.call rfl (.check rfl sub (.call rfl ?_)))
    all_goals refine .jump rfl (.check rfl add (.call rfl (.jump rfl ?_)))
    all_goals refine .call rfl (.mapped rfl (.jump rfl (.jump rfl ?_)))
    all_goals refine .check rfl newOk (.jump rfl (.check rfl oldOk (.jump rfl ?_)))
    all_goals refine .check rfl (fun bad => bad deltaOk) (.call rfl ?_)
    all_goals refine .trim [1, 2, 3, 31, 33, 39, 46, 52, 66] ?_
    all_goals
      change Before _ _ _ _ 24 (pack (saved c page i v ++ [(66, .word (total c page))])) _
    all_goals refine .check rfl usedOk (.jump rfl (.check rfl (fun bad => bad sumOk) ?_))
    all_goals refine .jump rfl (.check rfl small (.jump rfl (.yes rfl yh ?_)))
    all_goals exact .jump rfl (.jump rfl (.trim [80, 1, 2, 3, 31, 33, 39, 46, 52] endLoop))
  · cases nested <;> exact .check rfl (Nat.not_lt_of_ge lo) (.done rfl rfl)

end EditRoute
