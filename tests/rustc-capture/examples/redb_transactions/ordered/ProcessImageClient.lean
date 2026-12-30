-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProcessImage
import QueueDeviceProof
import ClaimImageProof

namespace MVCC.ProcessImage
open ProcessLines

abbrev Nested := Row (ReplayDevice.Tracked (QueueDevice.Machine QueueDevice.Log))
  (ReplayDevice.Tracked ClaimDevice.State)

theorem tests (s ps) : ∃ calls : List ClaimImage.Sample, Testing s ps calls := by
  induction ps generalizing s with
  | nil => exact ⟨[], trivial⟩
  | cons p ps ih =>
    obtain ⟨i, start⟩ := ClaimImage.law.1 s p
    obtain ⟨rest, tail⟩ := ih (ClaimFrames.after s p)
    exact ⟨i :: rest, start, tail⟩

theorem inputs (s rows) : ∃ calls : List Nested, Copying s rows calls := by
  induction rows generalizing s with
  | nil => exact ⟨[], trivial⟩
  | cons row rows ih =>
    obtain ⟨i, ps⟩ := row
    let out := collect s ps
    obtain ⟨clone, c⟩ := (QueueDevice.law.2 i ps).1.available
    obtain ⟨checks, t⟩ := tests s ps
    obtain ⟨replace, r⟩ := (QueueDevice.law.2 i out.kept).2.available
    obtain ⟨rest, tail⟩ := ih out.state
    exact ⟨⟨clone, checks, replace⟩ :: rest, c, t, r, tail⟩

variable {M C : Type} {s : Unpersisted.State} {ps : List Nat} {rows : Rows}

theorem filters {calls : List (ClaimImage.Calls C)} (h : Testing s ps calls) :
    ∃ visits, Tested s ps calls visits ∧ Visits s ps visits := by
  induction ps generalizing s calls with
  | nil =>
    cases calls with
    | nil => exact ⟨[], trivial, trivial⟩
    | cons => cases h
  | cons p ps ih =>
    cases calls with
    | nil => cases h
    | cons i rest =>
      obtain ⟨start, next⟩ := h
      obtain ⟨v, ran⟩ := (ClaimImage.law.2 s p C i start).1
      obtain ⟨vs, done, boxed⟩ := ih next
      exact ⟨v :: vs, ⟨ran, done⟩, ran.input, boxed⟩

theorem lines {calls : List (Row M C)} (h : Copying s rows calls) :
    ∃ ts, Copied s rows calls ts ∧ ProcessLines.Bound s rows ts := by
  induction rows generalizing s calls with
  | nil =>
    cases calls with
    | nil => exact ⟨[], trivial, trivial⟩
    | cons => cases h
  | cons row rows ih =>
    obtain ⟨k, ps⟩ := row
    cases calls with
    | nil => cases h
    | cons i rest =>
      obtain ⟨input, tests, output, tail⟩ := h
      have clone := (QueueDevice.law.2 k ps).1
      have write := (QueueDevice.law.2 k (collect s ps).kept).2
      obtain ⟨a, ca⟩ := clone.records
      obtain ⟨b, cb⟩ := write.records
      obtain ⟨vs, ran, seen⟩ := filters tests
      obtain ⟨ts, done, bound⟩ := ih tail
      exact ⟨⟨a, vs, b⟩ :: ts, ⟨clone.bound M _ input a ca, ran, write.bound M _ output b cb,
        done⟩, ca, seen, cb, bound⟩

end MVCC.ProcessImage
