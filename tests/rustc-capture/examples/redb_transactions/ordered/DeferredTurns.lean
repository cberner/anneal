-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WorkerTrace
import MirEvidenceCommitMir
import BuddyMir
import UnpersistedMir
import TableMir

namespace MVCC.DeferredTurns
open Flow TypedCalls ReturnCode CommitCode MirEvidenceCommitMir

-- The allocator supplies two streams. The first filter appends
-- extracted pages to the vector. While persisting the remaining
-- rows the callback can append additional pages to the same vector.
structure Batch where
  initial : List Nat
  added : List Nat

def Batch.pages (b : Batch) := b.initial ++ b.added

def extracting : List Nat → List Nat → List Nat
  | [], rest => 0 :: rest
  | _ :: ps, rest => 1 :: extracting ps rest

def draining : List Nat → List Nat
  | [] => [0]
  | _ :: ps => 1 :: 1 :: draining ps

def after (data : Bool) (pages : List Nat) : Late → List Nat
  | .ok => [0, Slots.bit data, 0, 0] ++ draining pages
  | failure => volatilePath data failure

def path (b : Batch) (data : Bool) (late : Late) :=
  0 :: 0 :: extracting b.initial ([0, 0, 0] ++ after data b.pages late)

def next (i j : Nat) := Event.call i "core::iter::Iterator::next" [.result j]

def enter := [
  Event.call 24 "alloc::vec::Vec::<T, A>::extract_if" [.result 23,
    .op "core::ops::RangeFull" [],
    .op "transactions::WriteTransaction::non_durable_commit::{closure#1}" [member 1 1]],
  .call 25 "core::iter::IntoIterator::into_iter" [.result 24]]

def takeOne := [next 27 25,
  .call 29 "alloc::vec::Vec::<T, A>::push" [.result 101, payload 27]]

def pushes : List Nat → List Event
  | [] => [next 27 25]
  | _ :: ps => takeOne ++ pushes ps

def storeSystem := Event.call 34 TableMir.storeSystem.path
  [.input 1, payload 33, member 1 4, .result 13,
    .op "core::prelude::v1::Some" [.result 101]]

def flush := [storeSystem, deferredCall]

def allocation := Event.call 61 UnpersistedMir.trackPages.path
  [.result 106, member 1 4, .input 3]

def pin (stored : Bool) := Event.call 71 PublishMir.register.path
  [.result 65, .result 66, member 1 4, payload 69, if stored then .lit 1 else .field dataAndSystem 1]

def freeOne := [next 80 108,
  .call 84 BuddyMir.ignored.path [],
  .call 85 UnpersistedMir.tryFree.path [.result 82, payload 80, .result 84]]

def frees : List Nat → List Event
  | [] => [next 80 108]
  | _ :: ps => freeOne ++ frees ps

def tail (b : Batch) (data : Bool) : Late → List Event
  | .barrier => []
  | .lookup => [allocation]
  | .register => [allocation, pin data]
  | .ok => [allocation, pin data,
    .call 108 "core::iter::IntoIterator::into_iter" [.result 101]] ++ frees b.pages

def work : Event → Bool
  | .call i _ _ => [24, 25, 27, 29, 34, 55, 61, 71, 108, 80, 84, 85].contains i
  | _ => false

def Calls (b : Batch) (data : Bool) (r : Late) (t : Call) :=
  t.events.filter work = enter ++ pushes b.initial ++ flush ++ tail b data r

def Law := ∀ b data r,
  (∃ t, Uses body_volatileCommit (path b data r) t) ∧
    ∀ t, Uses body_volatileCommit (path b data r) t →
      Calls b data r t ∧ inspect t.events = some ⟨some .deferred, false, false, r.failed⟩

end MVCC.DeferredTurns
