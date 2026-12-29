-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardPublishSpec
import EntryStore

namespace Update.Guard
open Spec TreeFlow PageLog

variable {c : Config} {d : Directory} {s held db : Store}
  {rs ts : List Request} {j : RemovePath.Job}

private theorem suffix (ran : PageLog.execute c s rs = some held)
    (ready : Prepared c d (rs ++ ts))
    (logged : Checked Enables c d s (rs ++ ts))
    (all : PageLog.execute c s (rs ++ ts) = some db) :
    Prepared c (final d rs) ts ∧ Checked Enables c (final d rs) held ts ∧
    PageLog.execute c held ts = some db := by
  induction rs generalizing d s with
  | nil =>
    cases Option.some.inj ran
    exact ⟨ready, logged, all⟩
  | cons r rs ih =>
    rw [List.cons_append] at ready logged all
    obtain ⟨_, out, took, _, _, rest⟩ := logged
    rw [PageLog.execute, took] at ran all
    exact ih ran ready.2 rest all

private theorem separate {σ : Type} {a : Direct.Backend σ} {x y : σ}
    (run : Direct.Run a c x (rs ++ ts) y) :
    ∃ z, Direct.Run a c x rs z ∧ Direct.Run a c z ts y := by
  induction rs generalizing x with
  | nil => exact ⟨x, .nil _, run⟩
  | cons r rs ih =>
    rw [List.cons_append] at run
    cases run with
    | step er write rest =>
      obtain ⟨z, start, tail⟩ := ih rest
      exact ⟨z, .step er write start, tail⟩

private theorem pending (delay : j.delayed = true) (same : held j.a.p = some j.a.page)
    (ready : Prepared c d j.pending) (logged : Checked Enables c d held j.pending)
    (ran : PageLog.execute c held j.pending = some db) :
    Pending c j held db := by
  unfold RemovePath.Job.pending at ready logged ran
  rw [ite_eq_left delay] at ready logged ran
  have ok := ready.1
  obtain ⟨i, slot⟩ := ok.2.2.2.2 rfl
  obtain ⟨page, got, ranges, leaf, legal, _, size, kw, vw⟩ := logged.1
  cases Option.some.inj (got.symm.trans same)
  have many := ok.2.2.2.1
  change j.a.ids.length < j.xs.length at many
  rw [slot] at many ranges legal
  refine ⟨i, slot, ?_, same, many, ?_, ranges, leaf, ?_⟩
  · rw [RemovePath.Job.pending, ite_eq_left delay, slot]
  · rw [PageLog.execute, effect, same, slot] at ran
    exact (Option.some.inj ran).symm
  · intro law
    exact law c held j.a.p j.xs j.a.page i leaf same size kw vw
      (legal.2 i (.head _))

theorem published (saved : s j.a.p = some j.a.page)
    (clean : j.delayed = true → Untouched rs j.a.p)
    (before : Verified c d s rs)
    (whole : Verified c d s (rs ++ j.pending))
    (ran : PageLog.execute c s (rs ++ j.pending) = some db) :
    Published c j d s rs db := by
  obtain ⟨held, prefixRun, _, _, _, frame⟩ := before.2.2
  obtain ⟨ready, logged, rest⟩ := suffix prefixRun whole.1 whole.2.1 ran
  have changes : j.delayed = true → Pending c j held db := by
    intro delay
    exact pending delay ((frame _ (clean delay)).1.trans saved) ready logged rest
  refine ⟨held, prefixRun, rest, ?_, changes, ?_⟩
  · intro immediate
    rw [RemovePath.Job.pending, immediate] at rest
    exact (Option.some.inj rest).symm
  intro σ a law x read tracks y run
  obtain ⟨z, start, endRun⟩ := separate run
  have view := ((Direct.settles before prefixRun σ a law x read tracks).2 z start).1
  refine ⟨z, start, view, endRun, ?_, ?_⟩
  · intro immediate
    rw [RemovePath.Job.pending, immediate] at endRun
    change Direct.Run a c z [] y at endRun
    cases endRun
    rfl
  · intro delay
    obtain ⟨i, _, one, same, _, out, _⟩ := changes delay
    rw [one] at endRun
    cases endRun with
    | step e write done =>
      cases done
      rw [out, here]
      change effect c (a.read z) j.a.p (.erase j.xs [i] true) = some _ at e
      rw [view, effect, same] at e
      cases Option.some.inj e
      exact write

end Update.Guard
