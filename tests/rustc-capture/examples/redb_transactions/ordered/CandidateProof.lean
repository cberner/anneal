-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CandidateClient
import LowestFramesProof

namespace MVCC.Candidate
open BitmapOps TakePlan TypedCalls MirEvidenceBuddyMir

theorem normal : Runs body_alloc [] :=
  records Links.law.allBuddyMir.link_alloc rfl

theorem rejected (low) : Runs (body low) (path low) := by
  cases low with
  | false => exact normal
  | true => exact records Links.law.allBuddyMir.link_findLow rfl

theorem failure {a d m} (low) (empty : Rejected a d m) :
    (∃ f, Failed a low d m f) ∧ ∀ f, Failed a low d m f → Exhaustion a low d m f := by
  constructor
  · obtain ⟨t, ran⟩ := (rejected low).1
    obtain ⟨u, checked, levels⟩ := (TakeFrames.law _ _ _ d).1 _ empty.1
    exact ⟨⟨t, u⟩, ran, levels, checked⟩
  · rintro f ⟨outer, levels, attempt⟩
    have checked := (TakeFrames.law _ _ _ _).2 _ attempt
    have full := empty.2
    rw [← levels] at full
    refine ⟨(rejected low).2 _ outer, checked, ?_, checked.1.exhausted.mp full⟩
    rw [← levels, checked.2.2, checked.1.unchanged full, full]

theorem located {a low p c r} (ok : InRegion r a low p c) :
    ∃ log, Bound a low p c log ∧ log.region = r := by
  cases ok with
  | @normal z d l i input hit =>
    obtain ⟨t, ran⟩ := normal.1
    obtain ⟨u, taken, rfl⟩ := (TakeFrames.law _ _ _ d).1 _ input
    exact ⟨_, .normal ran taken hit, rfl⟩
  | lowest run cut =>
    obtain ⟨calls, used⟩ := (LowestFrames.law _ _ _ _ _ _ _ run cut).1
    exact ⟨_, .lowest run cut used, rfl⟩

theorem available {a low p c} (ok : Ready a low p c) : ∃ log, Bound a low p c log := by
  obtain ⟨_, choice⟩ := ok
  obtain ⟨t, hit, _⟩ := located choice
  exact ⟨t, hit⟩

theorem served {a low p c} {log} (ok : Bound a low p c log) :
    Ready a low p c ∧ Seen a low p c log := by
  cases ok with
  | @normal r z d i t u outer attempt hit =>
    have nested := (TakeFrames.law _ _ _ _).2 _ attempt
    obtain ⟨picked, room⟩ := nested.1.reserved i hit
    refine ⟨⟨_, .normal attempt.1 hit⟩,
      ⟨rfl, normal.2 _ outer, nested, ?_, room⟩, .normal picked, fun h => by cases h⟩
    rw [nested.2.2, hit]
  | lowest run cut caller =>
    have checked := (LowestFrames.law _ _ _ _ _ _ _ run cut).2 _ caller
    exact ⟨⟨_, .lowest run cut⟩, ⟨rfl, _, _, _, checked⟩, checked.allocation,
      fun _ => checked.minimum⟩

theorem law : Law :=
  ⟨fun _ low _ _ => failure low, fun _ _ _ _ =>
    ⟨⟨available, fun ⟨_, ok⟩ => (served ok).1⟩, fun _ ok => (served ok).2⟩⟩

end MVCC.Candidate
