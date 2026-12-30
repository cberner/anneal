-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrackingFramesClient
import ReaderFramesProof
import CallRecords
import BuddyCodeProof

namespace MVCC.TrackingFrames
open MirEvidenceBuddyMir TypedCalls PageTracking

theorem loaded : Runs body_enabled [] :=
  records Links.law.allBuddyMir.link_enabled rfl

theorem outside (add b : Bool) : Runs (outer add) [Slots.bit b] := by
  cases add with
  | false => cases b <;> exact records Links.law.allBuddyMir.link_untrack rfl
  | true => cases b <;> exact records Links.law.allBuddyMir.link_track rfl

theorem inside (add : Bool) : Runs (inner add) [1, 1] := by
  cases add with
  | false => exact records Links.law.allBuddyMir.link_removeTracked rfl
  | true => exact records Links.law.allBuddyMir.link_addTracked rfl

theorem possible (x : Policy) (add : Bool) :
    (∃ s, Bound x add s) ↔ x ≠ .closed := by
  constructor
  · rintro ⟨s, run⟩ eq
    subst x
    have e := run.edit
    cases h : s.policy <;> rw [h] at e <;> cases e
  · intro live
    obtain ⟨u, test⟩ := loaded.1
    obtain ⟨v, check⟩ := (outside add (enabled x)).1
    cases x with
    | closed => exact False.elim (live rfl)
    | ignore => exact ⟨⟨u, v, none⟩, test, check, trivial⟩
    | track xs =>
      obtain ⟨t, step⟩ := (inside add).1
      exact ⟨⟨u, v, some t⟩, test, check, step⟩

theorem changeSet {t add} (p : Nat) (xs : List Nat) (run : Uses (inner add) [1, 1] t) :
    result p (.track xs) (some t) = update true add p (.track xs) := by
  cases add with
  | false =>
    have path := same Links.law.allBuddyMir.link_removeTracked
      BuddyCode.tracking.2.2.2.2.2.1 run
    rw [result, path]
    simp only [MirView.fold, List.foldl_cons, List.foldl_nil, Option.bind_some, applySet,
      Flow.member, Flow.unit, update]
    cases xs.contains p <;> rfl
  | true =>
    have path := same Links.law.allBuddyMir.link_addTracked
      BuddyCode.tracking.2.2.2.2.1 run
    rw [result, path]
    simp only [MirView.fold, List.foldl_cons, List.foldl_nil, Option.bind_some, applySet,
      Flow.member, Flow.unit, update]
    cases xs.contains p <;> rfl

theorem agree {data add p x s} (run : Bound (selected data x) add s) :
    returned data p x s = update data add p x := by
  have edit := run.edit
  unfold returned
  cases data with
  | false =>
    change Nested add .ignore s.policy at edit
    cases h : s.policy with
    | none => rfl
    | some _ => rw [h] at edit; cases edit
  | true =>
    change Nested add x s.policy at edit
    cases x with
    | ignore =>
      cases h : s.policy with
      | none => rfl
      | some _ => rw [h] at edit; cases edit
    | closed => cases h : s.policy <;> rw [h] at edit <;> cases edit
    | track xs =>
      cases h : s.policy with
      | none => rw [h] at edit; cases edit
      | some t =>
        rw [h] at edit
        change (result p (.track xs) (some t)).map id = _
        rw [changeSet (add := add) p xs edit]
        cases update true add p (.track xs) <;> rfl

theorem seen {data add p x s} (run : Bound (selected data x) add s) : Seen data add p x s := by
  refine ⟨loaded.2 _ run.load, (outside _ _).2 _ run.lock, agree run, ?_⟩
  intro y out
  have edit := run.edit
  unfold returned at out
  cases data with
  | false =>
    change Nested add .ignore s.policy at edit
    cases h : s.policy with
    | none => rfl
    | some _ => rw [h] at edit; cases edit
  | true =>
    change (result p x s.policy).map id = some y at out
    have same : result p x s.policy = some y := by
      cases eq : result p x s.policy <;> rw [eq] at out
      · cases out
      · exact out
    cases h : s.policy with
    | none =>
      rw [h] at same
      exact (Option.some.inj same).symm
    | some t =>
      rw [h] at same
      exact ReaderFrames.completed same

theorem law : Law := by
  intro data add p x
  refine ⟨possible _ _, fun _ run => seen run, ?_⟩
  intro y
  constructor
  · intro ok
    have live : selected data x ≠ .closed := by
      intro eq
      cases data with
      | false => cases eq
      | true =>
        change x = .closed at eq
        subst x
        cases ok
    obtain ⟨s, call⟩ := (possible _ add).mpr live
    exact ⟨s, call, (agree call).trans ok⟩
  · rintro ⟨s, call, out⟩
    exact (agree call).symm.trans out

end MVCC.TrackingFrames
