-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ClaimFramesClient
import CallbackProof
import TrackingCodeProof
import CallRecords
import ReaderFramesProof

namespace MVCC.ClaimFrames
open TypedCalls ReaderFrames Unpersisted
open MirEvidenceUnpersistedMir MirEvidenceTableMir

theorem paths (hit tracked last) : Runs body_take (path hit tracked last) := by
  cases hit
  · exact records Links.law.allUnpersistedMir.link_take rfl
  cases tracked
  · exact records Links.law.allUnpersistedMir.link_take rfl
  cases last <;> exact records Links.law.allUnpersistedMir.link_take rfl

theorem attempt (hit) : Runs body_tryFree [Slots.bit hit] := by
  cases hit <;> exact records Links.law.allUnpersistedMir.link_tryFree rfl

theorem releaseHelper :
    Runs MirEvidenceBuddyMir.body_releaseHelper [] :=
  records Links.law.allBuddyMir.link_releaseHelper rfl

theorem helper (hit) : (∃ a, Helper hit a) ∧ ∀ a, Helper hit a → Released hit a := by
  cases hit with
  | false =>
    refine ⟨⟨none, trivial⟩, ?_⟩
    intro a ok
    cases a
    · trivial
    · cases ok
  | true =>
    obtain ⟨a, used⟩ := releaseHelper.1
    refine ⟨⟨some a, used⟩, ?_⟩
    intro b ok
    cases b
    · cases ok
    · exact releaseHelper.2 _ ok

theorem available (s : State) (p : Nat) : ∃ a, Bound s p a := by
  obtain ⟨u, h⟩ := (paths (s.pages p) (tracking s p).1 (tracking s p).2).1
  obtain ⟨v, i⟩ := (attempt (s.pages p)).1
  obtain ⟨w, j⟩ := (helper (s.pages p)).1
  exact ⟨⟨u, v, w⟩, h, i, j⟩

theorem step {s : State} {p t} (ok : Uses body_take
    (path (s.pages p) (tracking s p).1 (tracking s p).2) t) :
    t.events.getLast? = some (.returned (.lit (Slots.bit (s.pages p)))) ∧
    Completed t (remove (s.pages p) (s.allocation p) p) s (after s p) := by
  let ⟨_, _, miss, clean, more, last⟩ := TrackingCode.claim
  have link := Links.law.allUnpersistedMir.link_take
  unfold after
  cases pending : s.pages p with
  | false =>
    rw [pending] at ok
    have trace := same link miss ok
    refine ⟨?_, completed ?_⟩ <;> rw [trace] <;> rfl
  | true =>
    rw [pending, tracking] at ok
    cases id : s.allocation p with
    | none =>
      rw [id] at ok
      have trace := same link clean ok
      refine ⟨?_, completed ?_⟩
      · rw [trace]; rfl
      · rw [trace, erase, id]; rfl
    | some n =>
      rw [id] at ok
      change Uses body_take (path true true (reduced s p n).isEmpty) t at ok
      cases isLast : (reduced s p n).isEmpty with
      | false =>
        rw [isLast] at ok
        have trace := same link more ok
        refine ⟨?_, completed ?_⟩
        · rw [trace]; rfl
        · rw [trace, erase, id]; rfl
      | true =>
        rw [isLast] at ok
        have trace := same link last ok
        refine ⟨?_, completed ?_⟩
        · rw [trace]; rfl
        · rw [trace, erase, id]; rfl

theorem free {hit a} (p : Nat) (run : Uses body_tryFree [Slots.bit hit] a) :
    a.events.getLast? = some (.returned (.lit (Slots.bit hit))) ∧
    Completed a (release p) [] (if hit then [p] else []) := by
  have link := Links.law.allUnpersistedMir.link_tryFree
  cases hit with
  | false =>
    have trace := same link TrackingCode.claim.1 run
    refine ⟨?_, completed ?_⟩ <;> rw [trace] <;> rfl
  | true =>
    have trace := same link TrackingCode.claim.2.1 run
    refine ⟨?_, completed ?_⟩ <;> rw [trace] <;> rfl

theorem seen {s p a} (ok : Bound s p a) : Seen s p a := by
  obtain ⟨ret, removed⟩ := step ok.owned
  obtain ⟨answer, freed⟩ := free p ok.free
  exact ⟨ret, answer, removed, freed, (helper _).2 _ ok.helper, Unpersisted.result _ _⟩

theorem visits (s p) : ∃ a, Filter s p a := by
  obtain ⟨t, keep⟩ := (records (ds := []) Links.law.allUnpersistedMir.link_keep rfl).1
  obtain ⟨u, callback⟩ := (records (ds := []) Links.law.allTableMir.link_volatileRelease rfl).1
  obtain ⟨v, nested⟩ := available s p
  exact ⟨⟨t, u, v⟩, keep, callback, nested⟩

theorem applied {s p a} (ok : Filter s p a) : Applied s p a := by
  have release := Links.law.allTableMir.link_volatileRelease
  exact ⟨same Links.law.allUnpersistedMir.link_keep TrackingCode.process.2.1 ok.test,
    same release TableCode.deferred.2.1 ok.callback, seen ok.nested, Callbacks.single _ _ _⟩

theorem law : Law :=
  ⟨AllocatorCalls.callbacks, fun s p => ⟨⟨available s p, fun _ => seen⟩, visits s p,
    fun _ => applied⟩⟩

end MVCC.ClaimFrames
