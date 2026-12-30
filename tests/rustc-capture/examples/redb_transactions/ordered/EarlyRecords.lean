-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyCallsClient
import EarlyTurnsProof
import SubmitCallsProof

namespace MVCC.EarlyCalls
open TypedCalls ReturnCode

theorem available {r : Repair} {stage : Stage} (restore : Bool) (n : Nat)
    (ok : stage.possible r = true) :
    ∃ s, Bound r restore stage s ∧ s.turns = n := by
  obtain ⟨s, submitted⟩ := SubmitCalls.available r.quick restore stage.route
  cases stage with
  | prepare e =>
    obtain ⟨t, used⟩ := (EarlyTurns.law n r e ok).1
    exact ⟨⟨s, some t, n⟩, ⟨ok, submitted, used⟩, rfl⟩
  | _ => exact ⟨⟨s, none, n⟩, ⟨ok, submitted, trivial⟩, rfl⟩

theorem stopped {r restore stage s} (ok : Bound r restore stage s) :
    Stopped r s.turns stage s.worker := by
  have use := ok.worker
  cases stage with
  | directory | record => cases eq : s.worker <;> rw [eq] at use <;> exact use
  | prepare e =>
    cases eq : s.worker with
    | none => rw [eq] at use; cases use
    | some t =>
      rw [eq] at use
      exact (EarlyTurns.law s.turns r e ok.possible).2 t use

theorem last {log : List Flow.Event} {source branch ret : Nat}
    (ok : residual log source branch ret = true) :
    log.getLast? = some (.returned (.result ret)) := by
  unfold residual at ok
  have h := (Bool.and_eq_true_iff.mp ok).2
  split at h
  · next n eq =>
      cases beq_iff_eq.mp h
      exact eq
  · cases h

theorem verified {r n} {e : Early} {t : Call} (ok : Stopped r n (.prepare e) (some t)) :
    ∃ n, t.events.getLast? = some (.returned (.result n)) ∧
      site (some e.mode) n = some (.prepare e) := by
  have check : e.checked t.events = true := ok.2.1
  cases e <;> unfold Early.checked at check <;> exact ⟨_, last check, rfl⟩

end MVCC.EarlyCalls
