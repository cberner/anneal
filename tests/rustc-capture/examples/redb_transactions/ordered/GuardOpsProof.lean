-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardOpsClient
import ReaderOpenProof
import CutoffProof

namespace MVCC.GuardOps
open Isolation PublicMap

variable {f : File} {x y : State} {op : Access}

theorem effect (ok : Valid (api f) x) (read : Reading (api f) x op y) :
    Effect x op y := by
  let counts := ReaderCounts.law.2.2 _ x.db.readers (others x) ok.readers
  cases read with
  | begin => exact ⟨rfl, rfl, counts.1 _, Readers.installed ok.readers _⟩
  | failed | reject | answer => exact ⟨rfl, rfl⟩
  | attach parent k atI has kind _ =>
    let shared := (counts.2 _ _ _ atI has).2.1 k kind
    exact ⟨_, atI, has, rfl, shared, ReaderOwners.constructors _ _, shared.2.1⟩
  | owned parent action atI has kind _ =>
    have role : parent.kind.role = action.output.parent := by
      rw [kind]
      cases action <;> rfl
    let delivered := (counts.2 _ _ _ atI has).2.2 action.output role
    exact ⟨_, atI, has, delivered.1, rfl, ReaderOwners.yields _ _, delivered.2⟩
  | drop h atI has =>
    let freed := (counts.2 _ _ _ atI has).1
    exact ⟨_, atI, has, freed, rfl, freed.2.2.2⟩

theorem enter (ok : Valid (api f) x) (a : Attempt) :
    execute x a = some (result x (attempt x a).1 (attempt x a).2) ∧
    Reading (api f) x (attempt x a).1 (attempt x a).2 := by
  have evidence := ReaderOpen.law.2.2.2 _ x.db.header (others x)
    x.db.readers ok.readers
  cases a with
  | early fault =>
    have early := evidence.1 fault
    cases fault <;> exact ⟨early, .failed _⟩
  | build success =>
    cases success with
    | true =>
      have yes : attempt x (.build true) = (.begin x.db.readers.next, x.acquire) := by
        simp only [attempt, Bool.not_true, Bool.and_false]
        rfl
      rw [yes]
      exact ⟨(evidence.2.1 true (.inr rfl)).1, .begin⟩
    | false =>
      rw [attempt]
      cases root : x.current.user.root with
      | none => exact ⟨(evidence.2.1 false (.inl root)).1, .begin⟩
      | some b =>
        have present : x.current.user.root ≠ none := by rw [root]; intro eq; cases eq
        exact ⟨evidence.2.2 present, .failed _⟩

theorem accounting (x : State) : Accounting x := by
  have counts := (Cutoff.law.2.2.2.1 _ x.db (physical x)).2.1
  refine ⟨counts, (Cutoff.law.2.2.2.1 _ x.db x.tracker).2.1, ?_, ?_⟩
  · intro valid
    have eq : physical x = x.tracker := by
      rw [physical, valid]
      rfl
    unfold references others
    rw [eq]
    rfl
  · intro id live
    apply (counts _).mp
    apply ((Cutoff.ordered _).2 _).mpr
    exact List.mem_append_left _ live

theorem law : Law := by
  intro f x ok
  refine ⟨?_, fun _ _ => effect ok, accounting x⟩
  intro a
  let ⟨run, step⟩ := enter ok a
  exact ⟨run, step, effect ok step⟩

end MVCC.GuardOps
