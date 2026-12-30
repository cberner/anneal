-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PostCallsClient
import PostFailureProof
import DeferredCallsProof

namespace MVCC.PostCalls
open TypedCalls Outcome ReturnCode

theorem commit (job : Job) : ∃ t, Save job t := by
  cases job with
  | save sys io stored pin =>
    obtain ⟨t, mem⟩ := ((HeaderFrames.law Unit (initialDB ()).header
      (latest (initialDB ()).header)).1 io).1
    obtain ⟨reg, used⟩ := DeferredCalls.pinRecord stored (registration io pin)
    exact ⟨some ⟨t, reg⟩, mem, used⟩
  | _ => exact ⟨none, trivial⟩

theorem saved (job : Job) (t : Option Commit) (ok : Save job t) : Saved job t := by
  cases job with
  | save sys io stored pin =>
    cases t with
    | none => cases ok
    | some t =>
      exact ⟨fun _ h v => ((HeaderFrames.law _ h (Writers.extra v sys)).1 io).2 _ ok.1,
        DeferredCalls.pinned ok.2⟩
  | _ => cases t <;> exact ok

theorem available (released sweep) : ∃ s, Bound released sweep s := by
  cases sweep with
  | off => exact ⟨none, trivial⟩
  | extract b =>
    obtain ⟨t, used⟩ := (PostFailure.law b released).1
    exact ⟨some ⟨t, none⟩, used, rfl⟩
  | empty b =>
    obtain ⟨_, path⟩ := TypedCalls.bind (postLaw.2.2.2 b).2.2.2.1
    obtain ⟨t, used, _⟩ := PostFrames.available path
    exact ⟨some ⟨t, none⟩, used, rfl⟩
  | freed b p ps job =>
    obtain ⟨_, path⟩ := TypedCalls.bind ((postLaw.2.2.2 b).2.2.2.2 p ps (afterJob job)).2
    obtain ⟨t, used, _⟩ := PostFrames.available path
    obtain ⟨mem, ok⟩ := commit job
    exact ⟨some ⟨t, mem⟩, used, ok⟩

theorem seen {released sweep s} (ok : Bound released sweep s) : Seen released sweep s := by
  cases sweep with
  | off =>
    cases s with
    | none => exact ⟨rfl, rfl⟩
    | some s => cases ok
  | extract b =>
    cases s with
    | none => cases ok
    | some s =>
      have raw := PostFailure.seen ok.1
      refine ⟨?_, ok.1.order, raw.calls, ok.2⟩
      rw [read, raw.error]
      rfl
  | empty b =>
    cases s with
    | none => cases ok
    | some s =>
      have raw := PostFrames.seen ok.1
      have endAt := (postLaw.2.2.2 b).2.2.2.1
      rw [raw.log, Option.bind_some] at endAt
      refine ⟨?_, ok.1.order, raw.calls, ok.2⟩
      rw [read, endAt]
      rfl
  | freed b p ps job =>
    cases s with
    | none => cases ok
    | some s =>
      have raw := PostFrames.seen ok.1
      have endAt := ((postLaw.2.2.2 b).2.2.2.2 p ps (afterJob job)).2
      rw [raw.log, Option.bind_some] at endAt
      refine ⟨?_, ok.1.order, raw.calls, saved _ _ ok.2⟩
      rw [read, endAt]
      rfl

theorem law : Law := fun _ _ => ⟨available _ _, fun _ => seen⟩

end MVCC.PostCalls
