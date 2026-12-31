-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiOpenSpec
import TableApiRange
import TableReadLaws

namespace TableApi
open Spec Dispatch Point

private theorem full (h root tree) : Full h root tree := by
  exact ⟨⟨rfl, rfl, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩,
    rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

private theorem half (h root tree f x y) : HalfOpen h root tree f x y := by
  cases f <;> exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

private theorem words (h root tree a b) : PairOpen h root tree true a b := by
  cases a <;> cases b <;> exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

private theorem slices (h root tree a b) : PairOpen h root tree false a b := by
  cases a <;> cases b <;> exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

private theorem pair (h root tree f a b) : PairOpen h root tree f a b := by
  cases f
  · exact slices _ _ _ _ _
  · exact words _ _ _ _ _

theorem source {f c cmp s d t} (types : Types f c) (order : KeyOrder c cmp)
    (valid : Update.Valid c s d t) (small : (Update.rows t).length < 2 ^ 64) (sum : Nat) :
    ∃ root tree, Source f s sum t root tree := by
  have point := Point.lookupLaw types order
  cases t with
  | none => exact ⟨_, _, rfl, rfl, point.2.1 _⟩
  | some t =>
    rw [Update.singleton] at small
    obtain ⟨_, _, image, stored, init, _⟩ := point.2.2 s d t valid small (request sum)
    exact ⟨_, _, image, stored, rfl, rfl, init⟩

theorem openLaw : OpenLaw := by
  intro f c cmp types order s d t valid small h sum
  obtain ⟨root, tree, live⟩ := source types order valid small sum
  refine ⟨root, tree, live, full _ _ _, half _ _ _ _, pair _ _ _ _, ?_⟩
  intro allow a b lo hi ds
  apply rangeLaw f c cmp types order s allow d t _ a b lo hi ds
  cases t with
  | none => trivial
  | some t =>
    rw [Update.singleton] at small
    exact ⟨Nat.le_of_lt (Point.height valid small), valid⟩

end TableApi
