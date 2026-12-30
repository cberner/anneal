-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeferredPin

namespace MVCC.DeferredTurns
open Flow TypedCalls MirView TypedSteps WorkerLoop ReturnCode MirEvidenceCommitMir

variable {ds : List Nat} {jobs : List Event} {s : MirView.State}

theorem release (head : clean (1 :: 1 :: ds) jobs s) :
    clean ds (jobs ++ freeOne) (blocks body_volatileCommit 8 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    exact ⟨rfl, rfl, ⟨rfl, rfl, trivial⟩, seen, past.more rfl⟩
  | _ => cases head

theorem exhausted (head : clean [0] jobs s) :
    Ends body_volatileCommit work s (outcome .ok) (jobs ++ [next 80 108]) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    exact stop 5 rfl rfl rfl seen (past.more rfl)
  | _ => cases head

theorem drain (ps) (head : clean (draining ps) jobs s) :
    Ends body_volatileCommit work s (outcome .ok) (jobs ++ frees ps) := by
  induction ps generalizing s jobs with
  | nil => exact exhausted head
  | cons p ps ih =>
    have done := ih (release head)
    rw [List.append_assoc] at done
    exact Ends.before (count _ s 8) done

theorem finish (b data r) (head : preparing (after data b.pages r) jobs s) :
    Ends body_volatileCommit work s (outcome r) (jobs ++ tail b data r) := by
  cases r with
  | barrier =>
    rw [tail, List.append_nil]
    exact io head
  | lookup => exact Ends.before (count _ s 11) (lost (lookup head))
  | register =>
    have done := failed (lookup head)
    rw [List.append_assoc] at done
    exact Ends.before (count _ s 11) done
  | ok =>
    have done := drain b.pages (pinned (lookup head))
    rw [List.append_assoc jobs, List.append_assoc jobs] at done
    exact Ends.before (count _ s 19) done

theorem execution (b data r) :
    ∃ t, Uses body_volatileCommit (path b data r) t ∧
      Calls b data r t ∧ inspect t.events = some ⟨some .deferred, false, false, r.failed⟩ := by
  obtain ⟨s, ran, ready⟩ := gather (ds := after data b.pages r) b.initial (started _)
  obtain ⟨t, ended, report, jobs⟩ := finish b data r ready
  have all := (count body_volatileCommit (entry 0 (path b data r)) 24).trans (ran.trans ended)
  refine ⟨t, (iffUses _ _ _).mp all, jobs, WorkerTrace.law t _ ?_⟩
  rw [report]
  exact status r

theorem law : Law := by
  intro b data r
  obtain ⟨t, ran, result⟩ := execution b data r
  refine ⟨⟨t, ran⟩, ?_⟩
  intro u other
  cases ((TypedSteps.law _).2 _).2 t u ran other
  exact result

end MVCC.DeferredTurns
