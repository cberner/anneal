-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CutFlowSpec
import Init.Data.List.Lemmas

namespace TreeFlow.Cut
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

def state (a : Cut) (allow : Bool) (d : Disposition) :=
  pack [(1, helper a.c), (2, a.old), (3, a.ix), (4, boolean allow), (20, a.rd),
    (35, a.result d), (40, num a.p)]

def after (a : Cut) (allow own : Bool) (d : Disposition) :=
  a.decision allow own d ++
  if fast allow own d then a.bulkChange
  else a.bulkMove d ++ [released a.c a.p]

def AtChoice (a : Cut) (allow own : Bool) (d : Disposition) :=
  Run body_5 (success (a.completed (many a.ids) allow own d))
    24 (a.state allow d) (a.after allow own d)

theorem beginBulk (a : Cut) (allow own : Bool) (d : Disposition)
    (ne : a.ids ≠ []) (legal : Legal a.n a.ids)
    (next : a.AtChoice allow own d) : a.Bulk allow own d := by
  have last : (a.ids.map Data.word).getLast? =
      some (.word (a.ids.getLast ne)) := by
    rw [List.getLast?_map, List.getLast?_eq_some_getLast ne]
    rfl
  have i := legal.2 (a.ids.getLast ne) (List.getLast_mem _)
  refine .jump rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (.call rfl
    (.call rfl (.call rfl (.last rfl last (.jump rfl (.call rfl
    (.yes rfl i (.call rfl (.call rfl
    (.trim [1, 2, 3, 4, 20, 35, 40] ?_))))))))))))))
  exact next

theorem build (a : Cut) : a.Rebuild :=
  .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl (.done rfl rfl)))))))))

theorem free (a : Cut) : Trace body_68 [helper a.c, num a.p]
    [.call Site.releaseIf [allocator a.c, num a.p, tracking, .token 5] unit] unit :=
  .call rfl (.done rfl rfl)

theorem planned (a : Cut) : a.Planned := by
  unfold Planned choice disposition
  dsimp only
  cases Nat.eq_zero_or_pos a.kept with
  | inl empty =>
    rw [ite_eq_left empty, ite_eq_left empty]
    exact .call rfl (.yes rfl empty (.jump rfl (.done rfl rfl)))
  | inr pos =>
    have nonzero := Nat.ne_of_gt pos
    rw [ite_eq_right nonzero, ite_eq_right nonzero]
    cases Nat.lt_or_ge (keyStart a.c a.kept + a.bytes) (Nat.div a.c.pageSize 3) with
    | inl merge =>
      rw [ite_eq_left merge]
      exact .call rfl (.no rfl nonzero (.call rfl (.call rfl (.call rfl (.call rfl (.yes rfl merge (.jump rfl (.jump rfl (.done rfl rfl)))))))))
    | inr rebuild =>
      have keep := Nat.not_lt_of_ge rebuild
      rw [ite_eq_right keep]
      exact .call rfl (.no rfl nonzero (.call rfl (.call rfl (.call rfl (.call rfl (.no rfl keep (.jump rfl (.jump rfl (.done rfl rfl)))))))))

def moving (a : Cut) (d : Disposition) :=
  Run body_5 (success (a.outcome (many a.ids) d)) 44
    (pack [(1, helper a.c), (2, a.old), (3, a.ix), (20, a.rd),
      (35, a.result d), (40, num a.p)])
    (a.bulkMove d ++ [released a.c a.p])

theorem move (a : Cut) (d : Disposition) : a.moving d := by
  cases d with
  | delete => exact .jump rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl (.done rfl rfl)))))
  | merge => exact .jump rfl (.call rfl (.call rfl (.jump rfl (.jump rfl (.call rfl
    (.jump rfl (.done rfl rfl)))))))
  | rebuild => exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
    (.call rfl (.jump rfl (.done rfl rfl))))))))

theorem update (a : Cut) : a.AtChoice true true .rebuild := by
  refine .jump rfl (.call rfl (.jump rfl (.call rfl (.yes rfl rfl (.jump rfl
    (.call rfl (.jump rfl (.jump rfl (.call rfl (.call rfl (.call rfl
    (.call rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
    (.done rfl rfl)))))))))))))))))

theorem slow (a : Cut) (allow own : Bool) (d : Disposition)
    (h : fast allow own d = false) : a.AtChoice allow own d := by
  unfold AtChoice after completed
  rw [h]
  cases allow with
  | false => exact .jump rfl (.trim [1, 2, 3, 20, 35, 40] (move a d))
  | true =>
    cases own with
    | false => exact .jump rfl (.call rfl (.jump rfl (.jump rfl
        (.trim [1, 2, 3, 20, 35, 40] (move a d)))))
    | true =>
      have skip : tag d ≠ 2 := by
        cases d
        · decide
        · decide
        · contradiction
      exact .jump rfl (.call rfl (.jump rfl (.call rfl (.no rfl skip (.jump rfl
        (.trim [1, 2, 3, 20, 35, 40] (move a d)))))))

theorem execute (a : Cut) (ne : a.ids ≠ []) (legal : Legal a.n a.ids) :
    a.Execution := by
  refine ⟨a.planned, ?_, fun _ => a.build, a.free⟩
  intro allow own
  refine beginBulk _ _ _ _ ne legal ?_
  cases h : fast allow own a.choice with
  | false => exact slow a allow own _ h
  | true =>
    cases e : a.choice <;> rw [e] at h
    · contradiction
    · contradiction
    · let ⟨left, right⟩ := Bool.and_eq_true _ _ |>.mp h
      rw [left, right]
      exact a.update

end TreeFlow.Cut
