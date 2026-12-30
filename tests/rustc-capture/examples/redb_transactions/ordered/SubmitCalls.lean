-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedCalls
import PostCode
import TrackingCode
import MirEvidenceCommitMir
import MirEvidenceFinishMir

namespace MVCC.SubmitCalls
open TypedCalls ReturnCode MirEvidenceCommitMir MirEvidenceFinishMir

inductive Route where
  | directory
  | record
  | worker (mode : Durability) (failed : Bool)

def Route.target : Route → Option Durability
  | .worker mode _ => some mode
  | _ => none

def Route.failed : Route → Bool
  | .worker _ failed => failed
  | _ => true

def path (quick restore : Bool) (r : Route) :=
  let tail := if r.failed then [1, 0] else [0, 1, 1]
  [Slots.bit quick, 0, Slots.bit restore] ++ match r with
    | .directory => [1]
    | .record => [0, 1, 1, 1, 1]
    | .worker .immediate _ => [0, 1, 1, 0, 1] ++ tail
    | .worker .deferred _ => [0, 0, 0, 0] ++ tail

-- On success disarm consumes the latch and drops its empty slot.
-- An error drops the live latch and runs the invalidation store.
structure Stack where
  outer : Call
  checked : Call
  arm : Call
  helper : Call
  latch : Call
  release : Call
  action : Call

def action (failed : Bool) :=
  if failed then body_invalidate else body_disarmLatch

structure Bound (quick restore : Bool) (r : Route) (s : Stack) : Prop where
  dispatch : Uses body_helper (path quick restore r) s.helper
  latched : Uses body_latched [Slots.bit (!r.failed), Slots.bit r.failed] s.latch
  armed : Uses body_armLatch [] s.arm
  dropped : Uses body_latchDrop [Slots.bit r.failed] s.release
  final : Uses (action r.failed) [] s.action
  entered : Uses body_checkedCommit [0, 1] s.checked
  called : Uses body_commit [] s.outer

def selected (s : Stack) := s.helper.events.filter (Flow.control
  [3, 4, 5, 10, 11, 14, 15, 16, 17, 24, 26, 27, 28, 29, 34, 35, 36,
    37, 44, 45, 47, 48, 99])

-- Distinguish a no-op from restoring a same-id savepoint. Read the
-- purge argument from the saved Option field and reject a second call.
def purge (slot : Option Nat) (s : Stack) : Option (Option Nat) :=
  let calls := (selected s).filter fun e => match e with
    | .call 11 _ _ => true
    | _ => false
  match calls with
  | [] => some none
  | [.call 11 name [.result 10, .field (.field (.input 1) 15) 0]] =>
    if name = UnpersistedMir.purge.path then slot.map some else none
  | _ => none

def wrote (log : List Flow.Event) := log.any fun e =>
  match e with
  | .store (.field (.result 2) 1)
      (.op "tree_store::page_store::page_manager::AllocatorState::Invalidated" []) => true
  | _ => false

def invalidated (s : Stack) := wrote s.action.events

structure Seen (quick restore : Bool) (r : Route) (s : Stack) : Prop where
  callee : CommitCode.selectCalls (path quick restore r) = some (selected s)
  reply : answer (selected s) = some (r.target, r.failed, r.failed)
  purged : ∀ id : Option Nat, id.isSome = restore → purge id s = some id
  latch : Flow.trace FinishMir.latched
    [Slots.bit (!r.failed), Slots.bit r.failed] = some s.latch.events
  arm : Flow.trace FinishMir.armLatch [] = some s.arm.events
  release : Flow.trace FinishMir.latchDrop [Slots.bit r.failed] = some s.release.events
  action : Flow.trace (if r.failed then FinishMir.invalidate else FinishMir.disarmLatch) [] =
    some s.action.events
  store : invalidated s = r.failed
  checked : Flow.trace FinishMir.checkedCommit [0, 1] = some s.checked.events
  outer : Flow.trace FinishMir.commit [] = some s.outer.events

def Law :=
  ∀ quick restore r, (∃ s, Bound quick restore r s) ∧
    ∀ s, Bound quick restore r s → Seen quick restore r s

end MVCC.SubmitCalls
