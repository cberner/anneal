-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AfterReleaseClient
import DeviceCallProof
import NativeWitness

namespace MVCC.AfterRelease
open DeviceCall MirEvidenceCommitMir

theorem valid (p) : Valid (request p) := by
  apply DeviceCall.law _ _ _ Links.law.allCommitMir.link_afterRelease 6
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem batch (ps) : ∃ xs : List (Sample ClaimDevice.State), Batch xs ps := by
  induction ps with
  | nil => exact ⟨[], .nil⟩
  | cons p ps ih =>
    obtain ⟨i, call⟩ := (valid p).available
    obtain ⟨xs, tail⟩ := ih
    exact ⟨i :: xs, .next call tail⟩

variable {M : Type} {xs : List (Call M)} {ps qs : List Nat}

theorem unique (h : Batch xs ps) (other : Batch xs qs) : qs = ps := by
  induction h generalizing qs with
  | nil => cases other; rfl
  | next head tail ih =>
    cases other with
    | next first rest =>
      have eq := congrArg (fun s : ClaimDevice.State => s.tags.locals 2)
        (first.initial.symm.trans head.initial)
      change TagRun.Cell.scalar _ = TagRun.Cell.scalar _ at eq
      rw [TagRun.Cell.scalar.inj eq, ih rest]

theorem link (h : Batch xs ps) (vs : List PostFrames.Visit)
    (order : vs.map PostFrames.Visit.page = ps)
    (calls : ∀ v, v ∈ vs → TypedCalls.Uses body_afterRelease [0] v.call) :
    Fired xs vs := by
  induction h generalizing vs with
  | nil => cases vs with
    | nil => exact .nil
    | cons => cases order
  | next head tail ih =>
    cases vs with
    | nil => cases order
    | cons v vs =>
      obtain ⟨e, rest⟩ := List.cons.inj order
      cases e
      exact .next ((valid _).bound _ _ head _ (calls v List.mem_cons_self))
        (ih vs rest (fun w mem => calls _ (List.mem_cons_of_mem _ mem)))

theorem law : Law := ⟨valid, batch, fun _ _ _ h => ⟨fun _ => unique h, link h⟩⟩

end MVCC.AfterRelease
