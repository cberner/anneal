-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryReleaseSpec
import EntryStore
import TreeEffect

namespace Direct
open Spec Dispatch TreeEdit TreeFlow PageLog TreeFlow.Grow TreeFlow.RemovePath

variable {σ : Type} {a : Backend σ} {x y z : σ}
  {c : Config} {d : Directory} {s : Store} {rs ts : List Request}
  {j : Job} {ids : List Page} {post : Store → Prop}

theorem Run.append (first : Run a c x rs y) (last : Run a c y ts z) :
    Run a c x (rs ++ ts) z := by
  induction first with
  | nil => exact last
  | step op update _ ih => exact .step op update (ih last)

theorem Run.release : Run a c x j.pending y ↔ Release a c x j y := by
  unfold Job.pending Release
  cases h : j.delayed with
  | false =>
    constructor
    · intro xs
      cases xs
      rfl
    · intro eq
      cases eq
      exact .nil _
  | true =>
    constructor
    · intro xs
      cases xs with
      | step op update tail =>
        cases tail
        exact ⟨_, op, update⟩
    · intro xs
      obtain ⟨out, op, update⟩ := xs
      exact .step op update (.nil _)

theorem Backed.written (ok : Backed c d s rs ids post) (law : a.Contract c)
    (source : a.read x = s) (start : a.Tracks x d) :
    Written a c x d rs post := by
  obtain ⟨_, _, db, _, _, _, _, same, holds⟩ := ok
  obtain ⟨progress, unique⟩ := same σ a law x source start
  refine ⟨progress, ?_⟩
  intro y ran
  obtain ⟨agree, tracked⟩ := unique y ran
  rw [agree]
  exact ⟨tracked, holds⟩

private theorem remaining (ready : Prepared c d (rs ++ ts)) :
    Prepared c (final d rs) ts := by
  induction rs generalizing d with
  | nil => exact ready
  | cons _ _ ih => exact ih ready.2

-- Every implementation can complete the pending operation starting
-- from every possible state at return, including stores that keep
-- different private metadata after the same publications.
theorem Backed.guarded (ok : Backed c d s (rs ++ j.pending) ids post)
    (pages : PageLog.Law) (support : Supported c)
    (before : Verified c d s rs) (saved : s j.a.p = some j.a.page)
    (keep : j.delayed = true → Untouched rs j.a.p)
    (law : a.Contract c) (source : a.read x = s) (start : a.Tracks x d) :
    Guarded a c x d rs j post := by
  obtain ⟨db, ran, present, free, _, frame⟩ := before.2.2
  obtain ⟨progress, unique⟩ := settles before ran σ a law x source start
  refine ⟨progress, ?_⟩
  intro held prefixRun
  obtain ⟨read, live⟩ := unique held prefixRun
  refine ⟨live, ?_, ?_, ?_⟩
  · intro delayed
    rw [read]
    exact (frame j.a.p (keep delayed)).1.trans saved
  · have valid := TreeFlow.verified pages support free present (remaining ok.1.1)
    obtain ⟨done, wrote, _⟩ := valid.2.2
    obtain ⟨y, next⟩ := (settles valid wrote σ a law held read live).1
    exact ⟨y, Run.release.mp next⟩
  · intro y released
    have suffixRun := Run.release.mpr released
    have full := prefixRun.append suffixRun
    exact ⟨suffixRun, full, (ok.written law source start).2 y full⟩

end Direct
