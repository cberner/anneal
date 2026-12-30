-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepStop
import SweepHandoffProof

namespace MVCC.SweepStop
open Reclaim Isolation Driver Driver.Loops PublicMap SweepLink
open GuardOps (State)

-- A service log only records the completed prefix. Realize it
-- with a legal offset in one of the fallible tables. In particular
-- there is no interruption inside a deferred data callback.
theorem position (m : Durability) (d u : Batch) (n : Nat) :
    ∃ site k, Site.Valid m d u site ∧ stop m d site = some k ∧
      NativeSweep.before m d u (some k) = NativeSweep.before m d u (some n) := by
  cases m with
  | deferred =>
    cases Nat.le_total n u.chunks.length with
    | inl le => exact ⟨.system n, n, le, rfl, rfl⟩
    | inr le =>
      refine ⟨.system u.chunks.length, _, Nat.le_refl _, rfl, ?_⟩
      have len : (SweepPlan.tag .system u).length = u.chunks.length := by
        rw [SweepPlan.tag, List.length_map]
      rw [NativeSweep.before, NativeSweep.before, SweepPlan.prefixJobs, SweepPlan.prefixJobs,
        ← len, List.take_length, List.take_of_length_le (Nat.le_trans (Nat.le_of_eq len) le)]
  | immediate =>
    cases Nat.le_total n d.chunks.length with
    | inl le => exact ⟨.data n, n, ⟨rfl, le⟩, rfl, rfl⟩
    | inr le =>
      cases Nat.le_total n (d.chunks.length + u.chunks.length) with
      | inl fits =>
        exact ⟨.system (n - d.chunks.length), n, Nat.sub_le_iff_le_add'.mpr fits,
          congrArg some (Nat.add_sub_of_le le), rfl⟩
      | inr all =>
        refine ⟨.system u.chunks.length, _, Nat.le_refl _, rfl, ?_⟩
        have len : (SweepPlan.jobs d u).length = d.chunks.length + u.chunks.length := by
          rw [SweepPlan.jobs, List.length_append, SweepPlan.tag, SweepPlan.tag,
            List.length_map, List.length_map]
        rw [NativeSweep.before, NativeSweep.before, SweepPlan.prefixJobs, SweepPlan.prefixJobs,
          ← len, List.take_length, List.take_of_length_le (Nat.le_trans (Nat.le_of_eq len) all)]

variable {x : State} {s : ServiceOps.State} {e : ReturnCode.Early} {b : Flush} {n : Nat}

theorem sample {t log} (input : SweepRecords.Bound x e.mode s t b log)
    (stores : EarlyLive.stores x e n log)
    (ok : match stage e with
          | .skipped => False
          | .failed => t ≠ none
          | .finished => t = none) :
    ∃ i, Started i x s e b n := by
  let a : SweepImage.Tables := ⟨log.source, log.data, log.system⟩
  obtain ⟨d, u, out, plan, calls, same⟩ := (SweepRecords.seen input).scheduled
  have pick : ∃ site, Site.Valid e.mode d u site ∧
      (stop e.mode d site = none ↔ t = none) ∧
      SweepPlan.perform e.mode s.pending
        (NativeSweep.before e.mode d u (stop e.mode d site)) = some out ∧
      b = NativeSweep.supply b log.system d u (stop e.mode d site) out := by
    cases t with
    | none => exact ⟨.complete, trivial, Iff.rfl, calls, same⟩
    | some k =>
      obtain ⟨site, j, valid, cut, prefixEq⟩ := position e.mode d u k
      refine ⟨site, valid, ?_, ?_, ?_⟩
      · rw [cut]
        constructor <;> intro h <;> cases h
      · rw [cut, prefixEq]
        exact calls
      · rw [cut]
        exact same
  obtain ⟨site, valid, full, ran, given⟩ := pick
  obtain ⟨i, start, counted, _⟩ := SweepHandoff.sample (rows := a) (s := s)
    input.read plan valid out ran given
  refine ⟨some ⟨a, site, i⟩, ?_, start, stores⟩
  unfold Fits
  cases c : stage e <;> rw [c] at ok
  · cases ok
  · change stop e.mode i.data site ≠ none
    rw [counted]
    exact fun h => ok (full.mp h)
  · change stop e.mode i.data site = none
    rw [counted]
    exact full.mpr ok

theorem supply (before : EarlyLive.Progress x s e b n) : ∃ i, Started i x s e b n := by
  unfold EarlyLive.Progress at before
  cases c : stage e <;> rw [c] at before
  · exact ⟨none, c, before⟩
  · obtain ⟨k, log, input, stores⟩ := before
    apply sample input stores
    rw [c]
    intro h
    cases h
  · obtain ⟨log, input, stores⟩ := before
    apply sample input stores
    rw [c]

end MVCC.SweepStop
