-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WorkerTrace
import QueueIndex
import MirEvidenceCommitMir
import UnpersistedMir
import AllocationMir
import BuddyMir
import TableMir
import HorizonMir
import FinishMir
import SaveMir

namespace MVCC.DurableTurns
open Flow TypedCalls ReturnCode MirEvidenceCommitMir

-- Each nonempty vector is stored under its own transaction id.
-- The system drain can run only on the successful memory path.
structure Batch where
  pending : QueueIndex.Vectors
  direct : List Nat

def storing : QueueIndex.Vectors → List Nat → List Nat
  | [], rest => 0 :: rest
  | _ :: rows, rest => 1 :: 0 :: storing rows rest

def clearing : List Nat → List Nat → List Nat
  | [], rest => 0 :: rest
  | _ :: ps, rest => 1 :: clearing ps rest

def finish : Option Bool → List Nat
  | none => [0]
  | some false => [1, 0, 0]
  | some true => [1, 0, 1, 0, 0]

def closing (b : Batch) (io : Bool) (post : Option Bool) :=
  if io then [1, 1, 0] else 0 :: clearing b.direct (finish post)

def path (b : Batch) (r : Repair) (io : Bool) (post : Option Bool) :=
  storing b.pending ([0, 0, 0, 0, 0, 0] ++ r.ds ++ (0 :: closing b io post))

def next (i j : Nat) := Event.call i "core::iter::Iterator::next" [.result j]

def enter := [Event.call 1 UnpersistedMir.flushData.path [.result 0],
  .call 2 "core::iter::IntoIterator::into_iter" [.result 1]]

def storeOne := [next 4 2,
  .call 7 TableMir.storeFor.path [.input 1, component 4 0, component 4 1]]

def records : QueueIndex.Vectors → List Event
  | [] => [next 4 2]
  | _ :: ps => storeOne ++ records ps

def sweep := [Event.call 31 TableMir.durableSweep.path [.input 1, .result 30],
  .call 137 HorizonMir.flushAllocations.path [.input 1, .input 3]]

def take := [Event.call 143 FinishMir.takePages.path [.result 142],
  .call 85 PublishMir.clear.path [.result 83, .result 84],
  .call 90 "alloc::vec::Vec::<T, A>::drain" [.result 89, .op "core::ops::RangeFull" []],
  .call 91 "core::iter::IntoIterator::into_iter" [.result 90]]

def freeOne := [next 93 91, .call 95 BuddyMir.ignored.path [],
  .call 97 AllocationMir.free.path [.result 142, payload 93, .result 95]]

def drain : List Nat → List Event
  | [] => [next 93 91, .call 102 SaveMir.applyCommit.path [.input 1]]
  | _ :: ps => freeOne ++ drain ps

def epilogue := Event.call 110 CommitMir.epilogue.path
  [.input 1, .input 2, .result 142, payload 37]

def after (b : Batch) (io : Bool) (post : Option Bool) :=
  if io then [] else take ++ drain b.direct ++ (if post.isSome then [epilogue] else [])

def work : Event → Bool
  | .call i _ _ => [1, 2, 4, 7, 31, 137, 76, 143, 85, 90, 91, 93, 95, 97, 102, 110].contains i
  | _ => false

def Calls (b : Batch) (io : Bool) (post : Option Bool) (t : Call) :=
  t.events.filter work =
    enter ++ records b.pending ++ sweep ++ [CommitCode.durableCall] ++ after b io post

def report (io : Bool) (post : Option Bool) : Report :=
  ⟨some .immediate, !io && post.isSome, false, io || post.getD false⟩

def Law := ∀ b r io post,
  (∃ t, Uses body_durableCommit (path b r io post) t) ∧
    ∀ t, Uses body_durableCommit (path b r io post) t →
      Calls b io post t ∧ inspect t.events = some (report io post)

end MVCC.DurableTurns
