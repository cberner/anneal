-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurablePublish

namespace MVCC.DurableTurns
open Flow TypedCalls MirView TypedSteps WorkerLoop ReturnCode MirEvidenceCommitMir

def finalizing (ds : List Nat) (jobs : List Event) :=
  Head 110 [(1, .input 1), (2, .input 2), (76, payload 37),
    (147, .result 142), (231, .lit 0), (232, .lit 0)] ds work attempt jobs

variable {s : MirView.State} {ds : List Nat} {jobs : List Event}

theorem off (head : cleaning [0, 0] jobs s) :
    Ends body_durableCommit work s (result false none) (jobs ++ drain []) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    exact stop 14 rfl rfl rfl seen (past.more rfl)
  | _ => cases head

theorem enabled (head : cleaning (0 :: 1 :: 0 :: ds) jobs s) :
    finalizing ds (jobs ++ drain []) (blocks body_durableCommit 12 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, seen, past.more rfl⟩
  | _ => cases head

theorem post (late : Bool) (head : finalizing (if late then [1, 0, 0] else [0]) jobs s) :
    Ends body_durableCommit work s (result false (some late)) (jobs ++ [epilogue]) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    cases late with
    | false => exact stop 9 rfl rfl rfl (seen.more rfl) (past.more rfl)
    | true =>
      exact stop 15 rfl rfl rfl
        (seen.more (ys := [epilogue, tried 111 110, arm 111 1, errorExit 114 111]) rfl)
        (past.more rfl)
  | _ => cases head

theorem returned (ps) (reply : Option Bool) (head : cleaning (clearing ps (finish reply)) jobs s) :
    Ends body_durableCommit work s (result false reply)
      (jobs ++ drain ps ++ (if reply.isSome then [epilogue] else [])) := by
  induction ps generalizing s jobs with
  | nil =>
    cases reply with
    | none =>
      change Ends _ _ _ _ (_ ++ [])
      rw [List.append_nil]
      exact off head
    | some late =>
      apply Ends.before (count _ s 12)
      apply post late
      apply enabled
      cases late <;> exact head
  | cons p ps ih =>
    have done := ih (giveBack head)
    rw [List.append_assoc jobs] at done
    exact Ends.before (count _ s 6) done

theorem close (b io reply) (head : published (closing b io reply) jobs s) :
    Ends body_durableCommit work s (result io reply) (jobs ++ after b io reply) := by
  cases io with
  | true =>
    change Ends _ _ _ _ (jobs ++ [])
    rw [List.append_nil]
    exact disk _ head
  | false =>
    have done := returned b.direct reply (takePages head)
    rw [List.append_assoc jobs, List.append_assoc jobs] at done
    exact Ends.before (count _ s 14) done

theorem execution (b : Batch) (r : Repair) (io reply) :
    ∃ t, Uses body_durableCommit (path b r io reply) t ∧
      Calls b io reply t ∧ inspect t.events = some (report io reply) := by
  obtain ⟨s, ran, ready⟩ := gather (ds := r.ds ++ (0 :: closing b io reply)) b.pending (started _)
  obtain ⟨t, done, log, jobs⟩ := close b io reply (checked (repaired r ready))
  have run := (count _ s (turns r)).trans ((count _ _ 8).trans done)
  have full := (count body_durableCommit (entry 0 (path b r io reply)) 4).trans (ran.trans run)
  refine ⟨t, (iffUses _ _ _).mp full, jobs, WorkerTrace.law t _ ?_⟩
  rw [log]
  exact status io reply

theorem law : Law := by
  intro b r io reply
  obtain ⟨t, ran, result⟩ := execution b r io reply
  refine ⟨⟨t, ran⟩, ?_⟩
  intro u other
  cases ((TypedSteps.law _).2 _).2 t u ran other
  exact result

end MVCC.DurableTurns
