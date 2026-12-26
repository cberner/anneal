-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Captured
import Anneal.MirWp.TbGetter
import Anneal.MirWp.TbFraming
import Anneal.Redb.EncodedUpdate

namespace RedbWriters
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.Redb Anneal.Redb.Encode Captured

/-- A successful finite run rules out semantic faults, abort and divergence. -/
def Returns (p : Program) (q : Query) (v : Val) (m : CallerMemory) : Prop :=
  WellFormedTbWith p tbProgramMeta q ∧ ¬ DivergesTbWith p tbProgramMeta q ∧
    ∀ o, BehaviorTbWith p tbProgramMeta q o ↔ o = .returned ⟨v, m⟩

private theorem termination {p : Program} {s : StateTb} {o : TerminalOut} {fuel : Nat}
    (h : runStepsLoopTb p tbProgramMeta fuel s = .done o) :
    ∃ n, SharedBorrow.Run p tbProgramMeta o s n := by
  induction fuel generalizing s with
  | zero => cases h
  | succ n ih =>
    change (match evalStepTbWith p tbProgramMeta 0 s with
      | .step u => runStepsLoopTb p tbProgramMeta n u
      | .done out => .done out
      | .fault k => .fault k) = .done o at h
    cases e : evalStepTbWith p tbProgramMeta 0 s with
    | fault k => rw [e] at h; cases h
    | done out =>
      rw [e] at h
      cases h
      exact ⟨1, .done e⟩
    | step u =>
      rw [e] at h
      let ⟨k, tail⟩ := ih (s := u) h
      exact ⟨k+1, .step e tail⟩

theorem returned {p q v m fuel}
    (h : runProgramTbWith p tbProgramMeta q fuel = .done (.returned ⟨v,m⟩)) :
    Returns p q v m := by
  unfold runProgramTbWith at h
  cases init : initStateTbWith p tbProgramMeta q with
  | error k => rw [init] at h; cases h
  | ok s =>
    rw [init] at h
    let ⟨_, run⟩ := termination (s := s) (p := p) (fuel := fuel) h
    exact run.exact_result init

/-- Replace the written prefix of one page, keeping any trailing free space. -/
def replacePage (s : Store) (p : PageNo) (raw : Bytes) : Store :=
  fun a => if a = p then some raw else s a

theorem wrote_prefix {s : Store} {p : PageNo} {old next tail : Bytes}
    (page : s p = some (old ++ tail)) (same : old.length = next.length) :
    Written s (replacePage s p (next ++ tail)) p (next ++ tail) := by
  refine ⟨⟨_, page, ?_⟩, ?_, ?_⟩
  · rw [List.length_append, List.length_append, same]
  · intro a other
    unfold replacePage
    exact ite_eq_right other
  · unfold replacePage
    exact ite_eq_left rfl

end RedbWriters
