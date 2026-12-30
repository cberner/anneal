-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableTurnsClient
import WorkerLoop

namespace MVCC.DurableTurns
open Flow TypedCalls MirView TypedSteps WorkerLoop ReturnCode MirEvidenceCommitMir

def saving (ds : List Nat) (jobs : List Event) :=
  Head 4 [(1, .input 1), (2, .input 2), (3, .input 3), (4, .input 4), (11, .result 2)]
    ds work [] jobs

def holding (ds : List Nat) (jobs : List Event) :=
  Head 21 [(1, .input 1), (2, .input 2), (3, .input 3), (4, .input 4)] ds work [] jobs

def updating (ds : List Nat) (jobs : List Event) :=
  Head 37 [(1, .input 1), (2, .input 2), (4, .input 4), (232, .lit 0)] ds work [] jobs

def repairing (ds : List Nat) (jobs : List Event) :=
  Head 140 [(1, .input 1), (2, .input 2), (4, .input 4), (76, payload 37), (94, payload 47),
    (231, .lit 1), (232, .lit 0)] ds work [] jobs

variable {s : MirView.State} {ds : List Nat} {jobs : List Event}

theorem started (ds) : saving ds enter (blocks body_durableCommit 4 (entry 0 ds)) :=
  ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩, rfl, rfl⟩

theorem stored (head : saving (1 :: 0 :: ds) jobs s) :
    saving ds (jobs ++ storeOne) (blocks body_durableCommit 8 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩, seen, past.more rfl⟩
  | _ => cases head

theorem header (head : saving (0 :: 0 :: ds) jobs s) :
    holding ds (jobs ++ [next 4 2]) (blocks body_durableCommit 10 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, trivial⟩, seen, past.more rfl⟩
  | _ => cases head

theorem alloc (head : holding (0 :: 0 :: ds) jobs s) :
    updating ds (jobs ++ sweep) (blocks body_durableCommit 14 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, trivial⟩, seen, past.more rfl⟩
  | _ => cases head

theorem erase (head : updating (0 :: 0 :: 0 :: ds) jobs s) :
    repairing ds jobs (blocks body_durableCommit 17 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, seen, past⟩
  | _ => cases head

theorem gather (rows : QueueIndex.Vectors)
    (head : saving (storing rows ([0, 0, 0, 0, 0, 0] ++ ds)) jobs s) :
    ∃ z, Steps body_durableCommit s z ∧ repairing ds (jobs ++ records rows ++ sweep) z := by
  induction rows generalizing s jobs with
  | nil =>
    have last := erase (alloc (header head))
    exact ⟨_, count _ s 41, last⟩
  | cons r rs ih =>
    obtain ⟨z, ran, finish⟩ := ih (stored head)
    rw [List.append_assoc jobs] at finish
    exact ⟨z, (count _ s 8).trans ran, finish⟩

end MVCC.DurableTurns
