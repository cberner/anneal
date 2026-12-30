-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LowestFramesClient
import MergeFramesProof
import TakeFramesProof
import LowestPlanProof

namespace MVCC.LowestFrames
open MergePlan (Region)
open BitmapOps
open LowestPlan (Race Turn)
open TakePlan (Input)

variable {r : Region} {a b : Grid} {z d n : Nat} {p : M1.Page} {ts : List Turn}

theorem snoc {f : Turn → Round → Prop} {cs t c}
    (before : rounds f ts cs) (after : f t c) :
    rounds f (ts ++ [t]) (cs ++ [c]) := by
  induction ts generalizing cs with
  | nil =>
    cases cs with
    | nil => exact ⟨after, trivial⟩
    | cons => cases before
  | cons u us ih =>
    cases cs with
    | nil => cases before
    | cons h rest => exact ⟨before.1, ih before.2⟩

theorem claim {l} (ok : Input r a z l) (d) :
    ∃ log, log.levels = l ∧ TakeFrames.Bound r a z d log := by
  obtain ⟨log, taken, levels⟩ := (TakeFrames.law r a z d).1 l ok
  exact ⟨log, levels, taken⟩

theorem refund (ok : RegionLimits.Valid r a p) : ∃ cs, returned r a p cs := by
  obtain ⟨cs, paid⟩ := MergeFrames.many (MergePlan.free r a p).visits
  exact ⟨cs, ok, paid⟩

theorem recorded (race : Race r a z d n p b ts) : ∃ cs, rounds (check r z) ts cs := by
  induction race with
  | first ok found =>
    obtain ⟨log, levels, taken⟩ := claim ok d
    exact ⟨[⟨log, []⟩], ⟨levels, taken, rfl⟩, trivial⟩
  | @miss n _ _ _ _ _ _ ok _ ih =>
    obtain ⟨cs, before⟩ := ih
    obtain ⟨log, levels, taken⟩ := claim ok (n+1)
    exact ⟨cs ++ [⟨log, []⟩], snoc before ⟨levels, taken, rfl⟩⟩
  | @improve n p b _ l j past _ ok found _ ih =>
    obtain ⟨cs, before⟩ := ih
    obtain ⟨log, levels, taken⟩ := claim ok (n+1)
    have prior := LowestPlan.ranked past
    have room := ((TakePlan.law _ _ _ _ _ ok).2.1.reserved j found).2
    obtain ⟨give, paid⟩ := refund (p := p) (r := r)
      (a := (TakePlan.take r b z (n+1) l).grid)
      ⟨prior.valid.size, by rw [prior.region]; exact room.free⟩
    exact ⟨cs ++ [⟨log, give⟩], snoc (c := ⟨log, give⟩) before ⟨levels, taken, paid⟩⟩
  | @retain n _ _ _ _ j _ _ ok found _ ih =>
    obtain ⟨cs, before⟩ := ih
    obtain ⟨log, levels, taken⟩ := claim ok (n+1)
    have room := ((TakePlan.law _ _ _ _ _ ok).2.1.reserved j found).2
    obtain ⟨give, paid⟩ := refund room
    exact ⟨cs ++ [⟨log, give⟩], snoc (c := ⟨log, give⟩) before ⟨levels, taken, paid⟩⟩

theorem seen {t c} (valid : check r z t c) : action r z t c := by
  obtain ⟨levels, taken, cash⟩ := valid
  refine ⟨levels, (TakeFrames.law _ _ _ _).2 _ taken, ?_⟩
  cases eq : t.loser with
  | none => rw [eq] at cash; exact cash
  | some p =>
    rw [eq] at cash
    have all := MergeFrames.actions cash.2
    exact ⟨all, MergeFrames.written (MergePlan.compute cash.1.size).path all⟩

theorem played {cs} (valid : rounds (check r z) ts cs) : rounds (action r z) ts cs := by
  induction ts generalizing cs with
  | nil => cases cs <;> exact valid
  | cons t ts ih =>
    cases cs with
    | nil => cases valid
    | cons c cs => exact ⟨seen valid.1, ih valid.2⟩

end MVCC.LowestFrames
