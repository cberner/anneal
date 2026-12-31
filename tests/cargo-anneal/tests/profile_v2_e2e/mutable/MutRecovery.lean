-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutRecoverySpec
import MutClose
import MutMap
import MutExact

namespace MutCursor
open Spec
open Scan (Data absent)

variable {a : Profile} {i j k : Image} {s t : State} {l r initial : List Entry}
  {replies : List Reply} {req : Request} {z last : Storage a} {why : Error}
  {log : List Event} {recovery : Recovery}

private theorem idle (ready : Ready a i s l r) (clear : s.run = absent) :
    Valid a i ∧ i.rows = l ++ r := by
  cases ready with
  | resting valid path => exact ⟨valid, path.rows⟩
  | postponed valid rows => exact ⟨valid, rows⟩
  | waiting => cases clear

private theorem afterSettle (ready : Ready a i s l r) (step : Settled z i l r s t log)
    (clear : t.run = absent) : Valid a i ∧ i.rows = l ++ r := by
  cases step with
  | stay => exact idle ready clear
  | seek => exact idle ready rfl

private theorem afterApply (ready : Ready a i s l r)
    (step : AppliedRun z i s l r j t log) : Valid a j ∧ j.rows = l ++ r := by
  cases step with
  | idle | deferred => exact idle ready rfl
  | flushed done => exact ⟨done.ready.1, done.ready.2.rows⟩

private theorem kept {pos} (priorMap : Exact initial (l ++ r) replies)
    (rows : Valid a j ∧ j.rows = l ++ r) :
    Recovered initial replies last i s l r req (clean j.root pos) (.stored j none) :=
  ⟨⟨⟨_, rfl⟩, rows.1, rows.2, idle_close _ _ _ _⟩, by rw [rows.2]; exact priorMap⟩

private theorem failedSplice {root} :
    Recovered initial replies last i s l r req (lost root) .spliceFailed :=
  ⟨rfl, (finalization (lost root) true _ []).2 prior (ended (prior_failure root false))⟩

-- A reversal or a move can install the old buffer, but cannot yet
-- have inserted or removed the entry requested by this call.
private theorem interrupted {f h desc xs image}
    (priorMap : Exact initial ((h.live desc xs).before ++ (h.live desc xs).after) replies)
    (fail : Interrupted z f i h desc xs why t log image) :
    Recovered initial replies last i s (h.live desc xs).before (h.live desc xs).after
      req t (afterFlush none image) := by
  cases fail with
  | splice => exact failedSplice
  | seek paid => exact kept priorMap ⟨paid.valid, paid.target.2.2.2⟩

-- Here the splice has already published the extended run. Count the
-- last key once, even though no successful reply acknowledges it.
private theorem eager {d e h xs first events q}
    (priorMap : Exact initial (l ++ r) replies)
    (offer : Offer z i s l r (descending d) e j h xs first events false)
    (added : Added a j h (descending d) xs e)
    (paid : Rebuilt z j h (descending d) (extendRun (descending d) xs e) k q) :
    Recovered initial replies last i s l r (.insert d e) (clean k.root absent)
      (.stored k (some e)) := by
  have rows := paid.target.2.2.2
  rw [added.2.1] at rows
  have contents := rows.trans added.1.2.2.1
  rw [offer.before, offer.after] at contents
  refine ⟨⟨d, rfl⟩, ⟨⟨_, rfl⟩, paid.valid, contents, idle_close _ _ _ _⟩, ?_⟩
  rw [← offer.before, ← offer.after] at priorMap
  obtain ⟨count, missing, update⟩ := added.1.2.2.2.2
  refine ⟨(priorMap.2 _).symm.trans missing, ?_, ?_⟩
  · rw [rows, count, Nat.add_right_comm, ← priorMap.1]
    rfl
  · intro key
    rw [rows, update, ← priorMap.2]
    rfl

private theorem recoverStep (priorMap : Exact initial (l ++ r) replies)
    (ready : Ready a i s l r) (failure : Failure z i s l r req why t log recovery) :
    Recovered initial replies last i s l r req t recovery := by
  cases req with
  | peek =>
    cases failure with
    | settle fail =>
      obtain ⟨_, rfl, _⟩ := fail
      exact kept priorMap (idle ready rfl)
    | visit step => exact kept priorMap (afterSettle ready step rfl)
    | detached =>
      refine ⟨rfl, rfl, fun h => (by cases h), closing _ _ _ _ _ ready last true, ?_⟩
      intro j closed
      rw [closed.rows]
      exact priorMap
  | change =>
    cases failure with
    | flush fail => exact interrupted priorMap fail
    | settle step => exact kept priorMap (afterApply ready step)
    | visit here => exact kept priorMap ⟨here.valid, here.path.rows⟩
    | pop => exact ⟨⟨_, rfl⟩, rfl, idle_close _ _ _ _⟩
  | insert =>
    cases failure with
    | seek _ fail =>
      obtain ⟨_, rfl, _⟩ := fail
      exact kept priorMap (idle ready rfl)
    | start _ step fail =>
      cases fail with
      | flush _ fail => exact interrupted priorMap fail
      | read source =>
        cases source with
        | idle => exact kept priorMap (afterSettle ready step rfl)
        | reverse _ done => exact kept priorMap ⟨done.ready.1, done.ready.2.rows⟩
    | flush offer added _ fail =>
      cases fail with
      | splice => exact failedSplice
      | seek paid => exact eager priorMap offer added paid

theorem afterError : AfterError := by
  intro a i s l r plan j t u v replies history ready z req why post log recovery failure last
  exact recoverStep (exactlyOnce _ _ _ _ _ _ _ _ _ _ _ history).2.1 ready failure

private theorem idle_error {pos root} : CleanUp last i s l r (clean root pos) :=
  ⟨blocked _, .inl ⟨rfl, rfl, idle_close _ _ _ _⟩⟩

theorem cleanup (ready : Ready a i s l r) (failure : Failure z i s l r req why t log recovery) :
    ∀ last : Storage a, CleanUp last i s l r t := by
  intro last
  have done := afterError _ _ _ _ _ _ _ _ _ _ _ .done ready _ _ _ _ _ _ failure last
  cases recovery with
  | stored j extra =>
    cases extra with
    | none =>
      obtain ⟨_, rfl⟩ := done.1.cursor
      exact idle_error
    | some e =>
      obtain ⟨_, rfl⟩ := done.2.1.cursor
      exact idle_error
  | buffered => exact ⟨blocked _, .inr (.inr ⟨done.2.1, done.2.2.1, done.2.2.2.1⟩)⟩
  | spliceFailed => exact ⟨blocked _, .inr (.inl ⟨_, done.1, done.2⟩)⟩
  | popFailed => rw [done.2.1]; exact idle_error

end MutCursor
