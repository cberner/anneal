-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeferredExtract

namespace MVCC.DeferredTurns
open Flow TypedCalls MirView TypedSteps WorkerLoop ReturnCode MirEvidenceCommitMir

def barrier := [CommitCode.deferredCall, tried 56 55]
def durableId := barrier ++ [tried 69 68]
def registered := durableId ++ [tried 74 71]

def outcome : Late → List Event
  | .barrier => (barrier ++ [arm 56 1, errorExit 59 56]) ++ [.returned (.result 59)]
  | .lookup => (durableId ++ [arm 69 1, errorExit 72 69]) ++ [.returned (.result 72)]
  | .register => (registered ++ [arm 74 1, errorExit 77 74]) ++ [.returned (.result 77)]
  | .ok => registered ++ [returnedUnit]

theorem status (r : Late) : inspect (outcome r) =
    some ⟨some .deferred, false, false, r.failed⟩ := by
  cases r <;> rfl

def found (data : Bool) (ds : List Nat) (jobs : List Event) :=
  Head 70 [(1, .input 1), (22, .result 101),
    (135, if data then .lit 1 else .field CommitCode.dataAndSystem 1),
    (140, .result 65), (143, .result 66), (147, member 1 4), (149, .result 69),
    (192, .lit 0)] ds work durableId jobs

def clean (ds : List Nat) (jobs : List Event) :=
  Head 80 [(1, .input 1), (168, .result 108)] ds work registered jobs

def consume := Event.call 108 "core::iter::IntoIterator::into_iter" [.result 101]

variable {ds : List Nat} {jobs : List Event} {s : MirView.State} {data : Bool}

theorem io (head : preparing [1, 1] jobs s) :
    Ends body_volatileCommit work s (outcome .barrier) jobs := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    exact stop 10 rfl rfl rfl (seen.more rfl) past
  | _ => cases head

theorem lookup (head : preparing (0 :: Slots.bit data :: ds) jobs s) :
    found data ds (jobs ++ [allocation]) (blocks body_volatileCommit 11 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    cases data <;> exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩,
      seen.more rfl, past.more rfl⟩
  | _ => cases head

theorem lost (head : found data [1, 0] jobs s) :
    Ends body_volatileCommit work s (outcome .lookup) jobs := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    exact stop 10 rfl rfl rfl (seen.more rfl) past
  | _ => cases head

theorem failed (head : found data [0, 1, 0] jobs s) :
    Ends body_volatileCommit work s (outcome .register) (jobs ++ [pin data]) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    exact stop 13 rfl rfl rfl (seen.more (ys := [tried 74 71, arm 74 1, errorExit 77 74]) rfl)
      (past.more rfl)
  | _ => cases head

theorem pinned (head : found data (0 :: 0 :: ds) jobs s) :
    clean ds (jobs ++ [pin data, consume]) (blocks body_volatileCommit 8 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    exact ⟨rfl, rfl, ⟨rfl, rfl, trivial⟩, seen.more rfl, past.more rfl⟩
  | _ => cases head

end MVCC.DeferredTurns
