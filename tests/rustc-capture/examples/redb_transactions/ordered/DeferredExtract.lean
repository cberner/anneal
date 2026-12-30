-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeferredTurnsClient
import WorkerLoop

namespace MVCC.DeferredTurns
open Flow TypedCalls MirView TypedSteps WorkerLoop ReturnCode MirEvidenceCommitMir

def live : Locals :=
  [(1, .input 1), (2, .input 2), (3, .input 3), (4, .input 4),
    (22, .result 101), (29, .result 13), (58, .result 25), (192, .lit 1)]

def pulling (ds : List Nat) (jobs : List Event) :=
  Head 27 live ds work [] jobs

def preparing (ds : List Nat) (jobs : List Event) :=
  Head 57 [(1, .input 1), (3, .input 3), (4, .input 4), (22, .result 101),
    (24, .field CommitCode.dataAndSystem 1), (115, .result 56), (192, .lit 1)]
    ds work [CommitCode.deferredCall, tried 56 55] jobs

variable {ds : List Nat} {jobs : List Event} {s : MirView.State}

def system (ds : List Nat) :=
  Head 12 [(1, .input 1), (2, .input 2), (3, .input 3), (4, .input 4),
    (22, .result 101), (26, .result 11), (192, .lit 1)] ds work [] []

theorem beforeLock (ds) : system ds (blocks body_volatileCommit 10 (entry 0 (0 :: ds))) :=
  ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, rfl, rfl⟩

theorem afterLock (head : system (0 :: ds) s) :
    pulling ds enter (blocks body_volatileCommit 14 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    refine ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, seen, ?_⟩
    exact past.more (ys := enter) rfl
  | _ => cases head

theorem started (ds) :
    pulling ds enter (blocks body_volatileCommit 24 (entry 0 (0 :: 0 :: ds))) :=
  afterLock (beforeLock _)

theorem push (head : pulling (1 :: ds) jobs s) :
    pulling ds (jobs ++ takeOne) (blocks body_volatileCommit 4 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, seen, past.more rfl⟩
  | _ => cases head

def updated (ds : List Nat) (jobs : List Event) :=
  Head 43 [(1, .input 1), (2, .input 2), (3, .input 3), (4, .input 4),
    (22, .result 101), (70, payload 35), (93, .result 41), (192, .lit 1)]
    ds work [] jobs

theorem store (head : pulling (0 :: 0 :: 0 :: ds) jobs s) :
    updated ds (jobs ++ [next 27 25, storeSystem]) (blocks body_volatileCommit 13 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, seen, past.more rfl⟩
  | _ => cases head

theorem publish (head : updated (0 :: ds) jobs s) :
    preparing ds (jobs ++ [CommitCode.deferredCall]) (blocks body_volatileCommit 12 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    refine ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, ?_, past.more rfl⟩
    exact seen.more (ys := [CommitCode.deferredCall, tried 56 55]) rfl
  | _ => cases head

theorem gather (pages : List Nat)
    (head : pulling (extracting pages (0 :: 0 :: 0 :: ds)) jobs s) :
    ∃ z, Steps body_volatileCommit s z ∧
      preparing ds (jobs ++ pushes pages ++ flush) z := by
  induction pages generalizing s jobs with
  | nil =>
    have last := publish (store head)
    rw [List.append_assoc] at last
    rw [List.append_assoc]
    exact ⟨_, (count _ s 25), last⟩
  | cons p ps ih =>
    obtain ⟨z, ran, finish⟩ := ih (push head)
    rw [List.append_assoc jobs] at finish
    exact ⟨z, (count _ s 4).trans ran, finish⟩

end MVCC.DeferredTurns
