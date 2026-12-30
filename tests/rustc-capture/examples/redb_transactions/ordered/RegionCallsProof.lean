-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RegionCallsClient
import RegionScanProof
import RetryFramesProof
import CandidateProof

namespace MVCC.RegionCalls
open BitmapOps RegionScan TypedCalls MirEvidenceBuddyMir

variable {a : Grid} {d : Nat} {hit : Option Nat} {bits : Plane} {last : List Plane}
  {ts : List Probe} {low : Bool}

theorem lookup : Runs body_find [] := records Links.law.allBuddyMir.link_find rfl

theorem searched {t} (found : BitmapSearch.search bits last = hit)
    (trace : Uses body_find [] t) : read bits last hit t := by
  have ran := lookup.2 t trace
  refine ⟨ran, ReaderFrames.completed ?_⟩
  have log : t.events = [.call 0 "core::ops::Index::index"
      [Flow.member 1 0, .op "Cast(IntToInt)" [.input 2]],
      BuddyCode.unset 1 (.result 0), .returned (.result 1)] :=
    Option.some.inj (ran.symm.trans rfl)
  rw [log, ← found]
  rfl

theorem available (low : Bool) (scan : Scan a d hit last bits ts) :
    ∃ us t, loop find (Candidate.Failed a low d) last hit t bits ts us := by
  obtain ⟨caller, ran⟩ := lookup.1
  induction scan with
  | done => exact ⟨[], caller, ran⟩
  | retry packed found miss later ih =>
    obtain ⟨us, t, tail⟩ := ih
    obtain ⟨f, failed⟩ := (Candidate.failure low miss).1
    exact ⟨⟨caller, f⟩ :: us, t, ran, failed, tail⟩

theorem performed {us t} (scan : Scan a d hit last bits ts)
    (calls : loop find (Candidate.Failed a low d) last hit t bits ts us) :
    loop read (Candidate.Exhaustion a low d) last hit t bits ts us := by
  induction scan generalizing us with
  | done packed found =>
    cases us with
    | nil => exact searched found calls
    | cons => cases calls
  | retry packed found miss later ih =>
    cases us with
    | nil => cases calls
    | cons u us =>
      exact ⟨searched found calls.1, (Candidate.failure low miss).2 _ calls.2.1,
        ih calls.2.2⟩

theorem law : Law := by
  intro a low d hit s
  constructor
  · refine ⟨?_, fun ⟨_, ok⟩ => ok.1⟩
    intro ok
    obtain ⟨t, ran⟩ := (RetryFrames.law low hit.isSome (misses s.steps)).1
    obtain ⟨us, u, calls⟩ := available low ok.2
    exact ⟨⟨t, us, u⟩, ok, ran, calls⟩
  · rintro log ⟨ok, ran, calls⟩
    exact ⟨(RetryFrames.law low hit.isSome _).2 _ ran hit d rfl,
      performed ok.2 calls, RegionScan.law _ _ _ _ ok⟩

end MVCC.RegionCalls
