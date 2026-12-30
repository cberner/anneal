-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SaveOwnerClient
import SaveBatchProof
import SaveGuardProof
import SaveNameProof

namespace MVCC.SaveOwner
open Reclaim SaveGuard

variable {M : Type} {p : Savepoint M} {ps : List (Savepoint M)}

def loses (name : Nat) (x : Savepoint M) := !(x.persistent || x.name != name)

theorem older (order : ∀ q, q ∈ ps → Saves.newer p q) :
    ps.filter (loses p.name) = [] := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    have ne := Nat.ne_of_lt (order q (.head _)).1
    have miss : loses p.name q = false := by simp [loses, ne]
    rw [List.filter_cons, miss, ite_eq_right (by decide)]
    exact ih (fun r mem => order r (.tail _ mem))

theorem single (order : ps.Pairwise Saves.newer) (member : p ∈ ps) :
    ps.filter (loses p.name) = if p.persistent then [] else [p] := by
  induction ps with
  | nil => cases member
  | cons q qs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp order
    cases member with
    | head =>
      rw [List.filter_cons, older first]
      cases flag : p.persistent <;> simp [loses, flag]
    | tail _ present =>
      have ne := (Nat.ne_of_lt (first _ present).1).symm
      have miss : loses p.name q = false := by simp [loses, ne]
      rw [List.filter_cons, miss, ite_eq_right (by decide)]
      exact ih tail present

theorem transferred (name : Nat) : Transferred name := by
  have a := SaveGuard.law.1
  have b := (SaveGuard.law.2 name).1
  refine ⟨a, b, ?_⟩
  intro M N i j t u
  have taken := (DeviceCall.Client.outcome a t).1
  have given := (DeviceCall.Client.outcome b u).1
  exact ⟨taken.trans given.symm, given⟩

theorem law : Law := by
  intro x ordered
  have state := SaveBatch.law.2 x
  refine ⟨state, ?_, ?_⟩
  · intro room
    have ids := SaveName.law _ _ x.current.user.id ordered room
    exact ⟨ids.1, fun _ => transferred _, ids.2⟩
  intro p member
  have calls := (SaveGuard.law.2 (key p)).2 (!p.persistent)
  refine ⟨⟨calls.1, calls.2.1, calls.2.2, fun _ _ _ _ _ =>
    SaveGuard.Client.compatible SaveGuard.law⟩, ?_⟩
  intro fits
  have batch := state.pins.drop p.name p.snap.id fits
  have gone : LivePins.saved p.snap.id false
      (x.tracker.saves.live.filter (loses p.name)) =
        (if p.persistent then 0 else 1) := by
    rw [single ordered.2 member]
    cases flag : p.persistent <;> simp [LivePins.saved, flag]
  rw [← gone]
  exact batch

end MVCC.SaveOwner
