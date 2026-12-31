-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutHistorySpec
import MutService
import MutCompare

namespace MutCursor
open Spec
open Scan (Data absent)

variable {a : Profile} {i : Image} {s t : State} {l r : List Entry}

theorem idle_close (root pos key : Data) (failed : Bool) :
    let t : State := ⟨root, pos, absent, key, false⟩
    Finished t failed accepted t [] := by
  intro t
  have skip : Body .flush t [.bits 0] accepted (clean root pos) [] :=
    no_run root pos false
  exact (finalization t failed t []).1 (ended skip)

theorem closing : Closing := by
  intro a i s l r ready z failed
  cases ready with
  | resting valid path =>
    exact .inl ⟨i, valid, path.rows, _, [], .idle rfl, rfl, rfl, idle_close _ _ _ _⟩
  | postponed valid rows cut =>
    exact .inl ⟨i, valid, rows, _, [], .idle rfl, rfl, rfl, idle_close _ _ _ _⟩
  | @waiting h desc xs w has =>
    have p := w.pending has
    cases answer : z.allocate i h xs with
    | failed why root =>
      exact .inr ⟨_, _, _, _, _, rfl, p, rfl, rfl, answer, (p.loss why root).2.1 failed⟩
    | grant b d supply =>
      obtain ⟨j, result⟩ := p.install supply
      obtain ⟨q, key⟩ := p.key
      have atGap := p.target supply result key
      have paid : Rebuilt z i h desc xs j q := by
        refine ⟨p, ?_, atGap⟩
        rw [answer]
        exact result
      exact .inl ⟨j, paid.valid, atGap.2.2.2, _, _, .flushed paid rfl rfl, rfl, rfl,
        (p.flushed paid.valid atGap).2.1 failed⟩

end MutCursor
