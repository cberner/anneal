-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyExit
import DeferredExtract

namespace MVCC.EarlyTurns.Deferred
open Flow TypedCalls ReturnCode MirView TypedSteps WorkerLoop MirEvidenceCommitMir

def locked (ds : List Nat) :=
  Head 12 [(1, .input 1), (2, .input 2), (3, .input 3), (4, .input 4),
    (22, .result 101), (26, .result 11), (192, .lit 1)] ds watch [] [pending, tried 4 3]

def pulling (ds : List Nat) (jobs : List Event) :=
  Head 27 DeferredTurns.live ds watch [] jobs

variable {s : MirView.State} {ds : List Nat} {jobs : List Event}

theorem sweepError (n r) :
    Ends body_volatileCommit watch (entry 0 (path n r .pending)) (seen .pending)
      (calls n r .pending) :=
  halted .pending 12 rfl rfl rfl rfl

theorem start (ds) : locked ds (blocks body_volatileCommit 10 (entry 0 (0 :: ds))) :=
  ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, rfl, rfl⟩

theorem first (n r) (head : locked [1, 1, 1] s) :
    Ends body_volatileCommit watch s (seen .firstFlush) (calls n r .firstFlush) := by
  cases s with
  | next pc env rest log =>
    obtain ⟨rfl, rfl, regs, same, past⟩ := head
    rw [← regs.same]
    exact halted .firstFlush 18 rfl rfl (same.more rfl)
      (past.more (ys := (failure .firstFlush).stop) rfl)
  | _ => cases head

theorem ready (head : locked (0 :: ds) s) :
    pulling ds flush (blocks body_volatileCommit 14 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, same, past⟩ := head
    rw [← regs.same]
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, same,
      past.more (ys := [tried 16 15]) rfl⟩
  | _ => cases head

theorem push (head : pulling (1 :: ds) jobs s) :
    pulling ds (jobs ++ pushed) (blocks body_volatileCommit 4 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, same, past⟩ := head
    rw [← regs.same]
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, same, past.more rfl⟩
  | _ => cases head

def After (e : Early) := e = .store ∨ e = .secondFlush ∨ e = .finalize

theorem final (e r) (late : After e) (head : pulling ((e.path r).drop 2) jobs s) :
    Ends body_volatileCommit watch s (seen e)
      (jobs ++ (entering r e ++ (failure e).stop)) := by
  cases s with
  | next pc env rest log =>
    obtain ⟨rfl, rfl, regs, same, past⟩ := head
    rw [← regs.same]
    rcases late with rfl | rfl | rfl
    · exact halted .store 20 rfl rfl (same.more rfl) (past.more rfl)
    · exact halted .secondFlush 26 rfl rfl (same.more rfl) (past.more rfl)
    · exact halted .finalize 29 rfl rfl (same.more rfl) (past.more rfl)
  | _ => cases head

theorem running (e r) (late : After e) (n : Nat)
    (head : pulling (repeatBefore [1] n ((e.path r).drop 2)) jobs s) :
    Ends body_volatileCommit watch s (seen e)
      (jobs ++ repeatBefore pushed n (entering r e ++ (failure e).stop)) := by
  induction n generalizing jobs s with
  | zero => exact final e r late head
  | succ n ih =>
    have out := ih (push head)
    rw [List.append_assoc jobs] at out
    exact out.before (count _ s 4)

theorem lateError (n r e) (late : After e) :
    Ends body_volatileCommit watch (entry 0 (path n r e)) (seen e) (calls n r e) := by
  let ds := repeatBefore [1] n ((e.path r).drop 2)
  have out := running e r late n (ready (start (0 :: ds)))
  have run := out.before (count _ (entry 0 (0 :: 0 :: ds)) 24)
  rcases late with rfl | rfl | rfl <;> exact run

theorem execution (n r) (e : Early) (mode : e.mode = .deferred) :
    Ends (body e.mode) watch (entry 0 (path n r e)) (seen e) (calls n r e) := by
  cases e with
  | pending => exact sweepError _ _
  | firstFlush => exact (first n r (start _)).before (count _ _ 10)
  | store => exact lateError _ _ _ (.inl rfl)
  | secondFlush => exact lateError _ _ _ (.inr (.inl rfl))
  | finalize => exact lateError _ _ _ (.inr (.inr rfl))
  | _ => cases mode

end MVCC.EarlyTurns.Deferred
