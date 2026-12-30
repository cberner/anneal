-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyExit

namespace MVCC.EarlyTurns.Durable
open Flow TypedCalls ReturnCode MirView TypedSteps WorkerLoop MirEvidenceCommitMir

def storing (ds : List Nat) (jobs : List Event) :=
  Head 4 [(1, .input 1), (2, .input 2), (3, .input 3), (4, .input 4), (11, .result 2),
    (232, .lit 1)] ds watch [] jobs

def holding (ds : List Nat) (jobs : List Event) :=
  Head 21 [(1, .input 1), (2, .input 2), (3, .input 3), (4, .input 4),
    (232, .lit 1)] ds watch [] jobs

def allocating (ds : List Nat) (jobs : List Event) :=
  Head 37 [(1, .input 1), (2, .input 2), (4, .input 4),
    (78, .result 137), (232, .lit 0)] ds watch [] jobs

def repairing (ds : List Nat) (jobs : List Event) :=
  Head 140 [(1, .input 1), (2, .input 2), (4, .input 4), (76, payload 37), (94, payload 47),
    (231, .lit 1), (232, .lit 0)] ds watch [] jobs

def failed (jobs : List Event) (r : Repair) (e : Early) (s : MirView.State) :=
  Ends body_durableCommit watch s (seen e) (jobs ++ (entering r e ++ (failure e).stop))

variable {s : MirView.State} {ds : List Nat} {jobs : List Event}

theorem started (ds) : storing ds [] (blocks body_durableCommit 4 (entry 0 ds)) :=
  ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, rfl, rfl⟩

theorem stored (head : storing (1 :: 0 :: ds) jobs s) :
    storing ds (jobs ++ previous) (blocks body_durableCommit 8 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, same, past⟩ := head
    rw [← regs.same]
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, same, past.more rfl⟩
  | _ => cases head

theorem header (head : storing (0 :: 0 :: ds) jobs s) :
    holding ds (jobs ++ [DurableTurns.next 4 2, tried 16 15]) (blocks body_durableCommit 10 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, same, past⟩ := head
    rw [← regs.same]
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩, same, past.more rfl⟩
  | _ => cases head

theorem sweptData (head : holding (0 :: 0 :: ds) jobs s) :
    allocating ds (jobs ++ [tried 25 24, sweep, tried 32 31])
      (blocks body_durableCommit 14 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, same, past⟩ := head
    rw [← regs.same]
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩, same, past.more rfl⟩
  | _ => cases head

theorem erase (head : allocating (0 :: 0 :: 0 :: ds) jobs s) :
    repairing ds (jobs ++ [tried 37 137, tried 47 46, tried 53 52])
      (blocks body_durableCommit 17 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, same, past⟩ := head
    rw [← regs.same]
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, same, past.more rfl⟩
  | _ => cases head

theorem first (e r) (atSite : e = Early.data ∨ e = .hold)
    (head : storing (e.path r) jobs s) : failed jobs r e s := by
  cases s with
  | next pc env rest log =>
    obtain ⟨rfl, rfl, regs, same, past⟩ := head
    rw [← regs.same]
    unfold failed
    rcases atSite with rfl | rfl
    · exact halted .data 13 rfl rfl (same.more (xs := []) rfl) (past.more rfl)
    · exact halted .hold 16 rfl rfl (same.more (xs := []) rfl) (past.more rfl)
  | _ => cases head

end MVCC.EarlyTurns.Durable
