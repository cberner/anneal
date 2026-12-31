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
import TableApiRead

namespace TableApi
open Spec Dispatch Point

private theorem full (h root tree) : Full h root tree := by
  exact ⟨⟨fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl,
    fun _ => ⟨fun _ => rfl, fun _ => rfl, rfl⟩⟩,
    fun _ => rfl, rfl, fun _ => ⟨fun _ => rfl, rfl, rfl⟩⟩

private theorem half (h root tree f x y) : HalfOpen h root tree f x y := by
  cases f <;> exact ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl,
    fun _ => ⟨fun _ => rfl, fun _ => rfl, rfl⟩⟩

private theorem unbounded (h root tree f b) : PairOpen h root tree f .unbounded b := by
  cases f <;> cases b <;> exact ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl,
    fun _ => ⟨fun _ => rfl, fun _ => rfl, rfl⟩⟩

private theorem included (h root tree f x b) : PairOpen h root tree f (.included x) b := by
  cases f <;> cases b <;> exact ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl,
    fun _ => ⟨fun _ => rfl, fun _ => rfl, rfl⟩⟩

private theorem excluded (h root tree f x b) : PairOpen h root tree f (.excluded x) b := by
  cases f <;> cases b <;> exact ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl,
    fun _ => ⟨fun _ => rfl, fun _ => rfl, rfl⟩⟩

private theorem pair (h root tree f a b) : PairOpen h root tree f a b := by
  cases a with
  | unbounded => exact unbounded _ _ _ _ _
  | included x => exact included _ _ _ _ x _
  | excluded x => exact excluded _ _ _ _ x _

theorem source {f c cmp s d t} (types : Types f c) (order : KeyOrder c cmp)
    (valid : Update.Valid c s d t) (small : (Update.rows t).length < 2 ^ 64)
    (h : Handles) (sum : Nat) :
    ∃ root tree, Source f s sum t root tree := by
  have reads := readLaw false f c cmp types order s d t valid small h sum
  cases t with
  | none => exact ⟨_, _, rfl, rfl, reads.1⟩
  | some t =>
    obtain ⟨image, stored, init, _⟩ := reads
    exact ⟨_, _, image, stored, rfl, rfl, init⟩

theorem openLaw : OpenLaw := by
  intro f c cmp types order s d t valid small h sum
  obtain ⟨root, tree, live⟩ := source types order valid small h sum
  refine ⟨root, tree, live, full _ _ _, half _ _ _ _, pair _ _ _ _, ?_⟩
  intro allow a b lo hi ds
  apply rangeLaw f c cmp types order s allow d t _ a b lo hi ds
  cases t with
  | none => trivial
  | some t =>
    rw [Update.singleton] at small
    exact ⟨Nat.le_of_lt (Point.height valid small), valid⟩

end TableApi
