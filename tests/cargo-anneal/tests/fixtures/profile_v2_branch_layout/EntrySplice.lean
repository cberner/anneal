-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntrySpliceSpec
import LiftFinish

namespace Direct.Splice
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.Lift PlanDelete

variable {b : Add} {byte : Bool} {es : List Event}

private def collect (byte : Bool) (b : Add) :=
  Before (Path.insert byte) 386 0 (state b)

private def loop (byte : Bool) (b : Add) (i : Nat) :=
  collect byte b 383
    (Dispatch.pack (state b ++ [(778, .range (i + 1) b.a.ps.length)]))

private def assembled (byte : Bool) (b : Add) :=
  collect byte b 386 (Dispatch.pack (state b))

private theorem one (i : Nat) (p : Page) (k : Bytes)
    (more : i + 1 < b.a.ps.length)
    (rest : loop byte b (i + 1) es) :
    loop byte b i (emit b.a (.copy i k :: b.emit (i + 1) p []) ++ es) := by
  have pos := Nat.not_lt_of_ge (Nat.succ_pos i)
  unfold Add.emit
  by_cases yes : i + 1 = b.l.i
  · rw [ite_eq_left yes]
    cases byte <;> exact .more rfl more (.jump rfl (.check rfl pos (.call rfl
      (.jump rfl
      (.call rfl (.yes rfl yes (.call rfl (.jump rfl (.call rfl
      (.call rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 590, 594, 603, 737, 778] (rest))))))))))))))
  rw [ite_eq_right yes]
  cases byte <;> exact .more rfl more (.jump rfl (.check rfl pos (.call rfl
    (.jump rfl
    (.call rfl (.no rfl yes (.call rfl (.jump rfl (.call rfl (.jump rfl
    (.call rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 590, 594, 603, 737, 778] (rest)))))))))))))))

private theorem many (i : Nat) (ps : List Page) (ks : List Bytes)
    (len : i + 1 + ps.length = b.a.ps.length)
    (size : ps.length = ks.length) (rest : assembled byte b es) :
    loop byte b i (emit b.a (b.tail i ps ks) ++ es) := by
  induction ps generalizing i ks with
  | nil =>
    have stop := Nat.le_of_eq len.symm
    cases ks
    · cases byte <;> exact .stop rfl stop (.jump rfl
      (.trim [1, 2, 590, 594, 603, 737] rest))
    · contradiction
  | cons p ps ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      have move : i + 1 + 1 + ps.length = b.a.ps.length := by
        rw [Nat.add_right_comm]
        exact len
      have more := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_of_eq move))
      have done := one i p k more (ih _ ks move (Nat.succ.inj size))
      rw [Add.tail]
      unfold Add.emit at done ⊢
      by_cases eq : i + 1 = b.l.i
      · rw [ite_eq_left eq] at done ⊢
        exact done
      rw [ite_eq_right eq] at done ⊢
      exact done

private theorem first (p : Page) (rest : loop byte b 0 es) :
    collect byte b 367 (Dispatch.pack (state b))
      (emit b.a (b.emit 0 p []) ++ Repair.count b.a :: es) := by
  unfold Add.emit
  by_cases left : 0 = b.l.i
  · rw [ite_eq_left left]
    cases byte <;> exact .yes rfl left.symm (.call rfl (.jump rfl (.call rfl
      (.call rfl (.jump rfl
      (.call rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 590, 594, 603, 737, 778] (rest))))))))))
  rw [ite_eq_right left]
  cases byte <;> exact .no rfl (Ne.symm left) (.call rfl (.jump rfl (.call rfl
    (.jump rfl (.call rfl
    (.jump rfl (.call rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 590, 594, 603, 737, 778] (rest)))))))))))

theorem prepared (byte : Bool) (b : Add) (seen : Visited b.l) :
    Prepared byte b := by
  have pos : 0 < b.a.ps.length := (Lift.validCall seen).2
  cases original : b.a.ps with
  | nil => rw [original] at pos; contradiction
  | cons p ps =>
    have links : b.a.ps.length = b.a.ks.length + 1 := seen.2.2.1
    rw [original] at links
    have len : 0 + 1 + ps.length = b.a.ps.length := by
      rw [original, Nat.add_comm]
      rfl
    have stop : assembled byte b [] := by
      cases byte <;> exact .cut ⟨rfl, _, _, rfl, rfl, rfl⟩
    have full := first p (many 0 ps b.a.ks len (Nat.succ.inj links) stop)
    rw [List.append_nil] at full
    have add := Nat.not_le_of_lt seen.2.2.2
    refine ⟨p, ps, original, ?_⟩
    cases byte <;> refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
    all_goals exact .call rfl (.check rfl add (.call rfl (.call rfl
      (.trim [1, 2, 590, 594, 603, 737] full))))

end Direct.Splice
