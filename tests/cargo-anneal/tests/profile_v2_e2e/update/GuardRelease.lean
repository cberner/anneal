-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateRunSpec
import EntryResponse
import EntryRelease
import FrameDelete

namespace Update.Guard
open Spec Dispatch TreeFlow TreeFlow.RemovePath TreeEdit PageLog

variable {fixed : Bool} {b : Direct.Instance} {c : Config}
  {t : Driver.Search} {k : Bytes} {sum n : Nat} {res after g : Data}
  {j : Job} {old : Option Bytes} {σ : Type} {a : Direct.Backend σ} {x z y : σ}
  {d : Directory} {rs : List Request} {db : Store}

-- There is one load, one recursive call and one root publication.
-- All three sites differ, so the actual payload supplied at the
-- recursive call is consistent with the answers on this execution.
theorem observed (ran : Forwarded b c t k sum n res after g) :
    ReturnedFrom fixed b c t k sum n res after g := by
  refine ⟨⟨⟨some after, _, [], success (present g), after⟩, ran.1, ?_⟩, ?_⟩
  · intro id args value mem
    refine ⟨fun _ => rfl, ?_⟩
    cases mem with
    | head =>
      intro x h
      cases h with
      | head => rfl
      | tail _ h =>
        cases h with
        | tail _ h => cases h with | tail _ h => cases h
    | tail _ mem =>
      cases mem with
      | head =>
        intro x h
        cases h with
        | tail _ h =>
          cases h with
          | head => rfl
          | tail _ h => cases h with | tail _ h => cases h
      | tail _ mem =>
        cases mem with
        | head =>
          intro x h
          cases h with
          | tail _ h =>
            cases h with
            | tail _ h => cases h with | head => rfl | tail _ h => cases h
        | tail _ mem => cases mem
  · intro o run accepted
    exact Direct.Observation.matchesRun run accepted ran trivial

theorem held {pick hs u ids}
    (erase : Erase pick j d db t hs u rs ids)
    (deleted : Deleted fixed b c t k sum n res after j old)
    (before : j.delayed = true → a.read z j.a.p = some j.a.page) :
    Held a fixed b c t k sum n res after j old z := by
  obtain ⟨i, v, slot, item, prev, _, hit, _, bubble, replyEq, run, wrap, reads, drops, get⟩ :=
    deleted
  have frames := Frame.erased erase slot hit bubble
  rw [replyEq] at frames
  exact ⟨i, v, slot, item, prev, hit, bubble, frames, observed run, wrap, reads,
    get _ before, drops⟩

-- Compare the state held by this caller with the pre-drop image,
-- independently of which private backend state produced the image.
theorem released (law : a.Contract c) (live : a.Tracks x d)
    (start : Direct.Run a c x rs z) (stop : Direct.Release a c z j y)
    (before : Verified c d (a.read x) rs)
    (published : Published c j d (a.read x) rs (a.read y)) :
    (j.delayed = false → y = z) ∧
    (j.delayed = true → Pending c j (a.read z) (a.read y)) := by
  obtain ⟨_, first, _, _, late, _⟩ := published
  constructor
  · intro now
    rw [Direct.Release, now] at stop
    exact stop
  · intro wait
    rw [((Direct.settles before first σ a law x rfl live).2 z start).1]
    exact late wait

end Update.Guard
