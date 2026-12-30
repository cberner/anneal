-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableStore

namespace MVCC.DurableTurns
open Flow TypedCalls MirView TypedSteps WorkerLoop ReturnCode MirEvidenceCommitMir

def attempt := [CommitCode.durableCall, tried 77 76]
def postCall := attempt ++ [epilogue, tried 111 110]

def result (io : Bool) (post : Option Bool) :=
  if io then (attempt ++ [arm 77 1, errorExit 80 77]) ++ [.returned (.result 80)]
  else match post with
    | none => attempt ++ [returnedUnit]
    | some false => postCall ++ [returnedUnit]
    | some true => (postCall ++ [arm 111 1, errorExit 114 111]) ++ [.returned (.result 114)]

theorem status (io : Bool) (post : Option Bool) :
    inspect (result io post) = some (report io post) := by
  cases io with
  | true => rfl
  | false =>
    cases post with
    | none => rfl
    | some late => cases late <;> rfl

def checksum (ds : List Nat) (jobs : List Event) :=
  Head 69 [(1, .input 1), (2, .input 2), (4, .input 4), (76, payload 37), (94, payload 47),
    (231, .lit 1), (232, .lit 0)] ds work [] jobs

def published (ds : List Nat) (jobs : List Event) :=
  Head 78 [(1, .input 1), (2, .input 2), (76, payload 37), (147, .result 142),
    (150, .result 77), (231, .lit 1), (232, .lit 0)] ds work attempt jobs

def cleaning (ds : List Nat) (jobs : List Event) :=
  Head 93 [(1, .input 1), (2, .input 2), (76, payload 37), (147, .result 142),
    (188, .result 91), (232, .lit 0)] ds work attempt jobs

def turns : Repair → Nat
  | .off => 2
  | .blocked => 6
  | .enabled => 9

variable {s : MirView.State} {ds : List Nat} {jobs : List Event}

theorem repaired (r : Repair) (head : repairing (r.ds ++ ds) jobs s) :
    checksum ds jobs (blocks body_durableCommit (turns r) s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    cases r <;>
      exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, seen, past⟩
  | _ => cases head

theorem checked (head : checksum (0 :: ds) jobs s) :
    published ds (jobs ++ [CommitCode.durableCall]) (blocks body_durableCommit 8 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    refine ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, ?_, past.more rfl⟩
    exact seen.more (ys := attempt) rfl
  | _ => cases head

theorem disk (post) (head : published [1, 1, 0] jobs s) :
    Ends body_durableCommit work s (result true post) jobs := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    exact stop 14 rfl rfl rfl (seen.more rfl) past
  | _ => cases head

theorem takePages (head : published (0 :: ds) jobs s) :
    cleaning ds (jobs ++ take) (blocks body_durableCommit 14 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, seen, past.more rfl⟩
  | _ => cases head

theorem giveBack (head : cleaning (1 :: ds) jobs s) :
    cleaning ds (jobs ++ freeOne) (blocks body_durableCommit 6 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, seen, past.more rfl⟩
  | _ => cases head

end MVCC.DurableTurns
