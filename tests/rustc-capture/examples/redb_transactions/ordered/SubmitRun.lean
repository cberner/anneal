-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SubmitCalls
import TagRun

namespace MVCC.SubmitRun
open MirEvidenceFinishMir MirEvidenceCommitMir TagRun SubmitCalls TypedCalls

-- The caller provides the two flags from the transaction, its
-- durability and return values of fallible services. No dispatch
-- decisions or cleanup flags are given to the machine.
structure Replies where
  mode : Durability
  directory : Bool
  record : Bool
  worker : Bool

def durable : Durability → Bool
  | .immediate => true
  | .deferred => false

def Replies.route (r : Replies) :=
  if r.directory then Route.directory
  else if durable r.mode && r.record then .record
  else .worker r.mode r.worker

-- The bool returned by PartialEq at 24 compares the same durability
-- field with the checked promotion for Immediate. The two final
-- is_empty checks are assertions, required to pass on a normal return.
def driver (quick restore : Bool) (r : Replies) : Inputs :=
  let mode := digit (durable r.mode)
  let writer : Cell := .fields (fun
    | 10 => .variant mode
    | 13 => .scalar (digit quick)
    | 15 => .variant (digit restore)
    | _ => .plain)
  ⟨put blank 1 writer, fun
    | 5 => .scalar 0
    | 14 | 60 | 65 | 77 | 81 => .result false
    | 17 => .result r.directory
    | 24 => .scalar mode
    | 34 => .result r.record
    | 47 | 48 => .result r.worker
    | 68 | 84 => .scalar 1
    | _ => .plain⟩

def workerSites (mode : Durability) :=
  match mode with
  | .immediate => [(34, false), (47, false)]
  | .deferred => [(48, false)]

def replies : Route → List (Nat × Bool)
  | .directory => [(14, false), (17, true)]
  | .record => [(14, false), (17, false), (34, true)]
  | .worker mode true => [(14, false), (17, false)] ++
    if durable mode then [(34, false), (47, true)] else [(48, true)]
  | .worker mode false => [(14, false), (17, false)] ++ workerSites mode ++
      [(60, false), (65, false), (77, false), (81, false)]

def drops : Route → List Nat
  | .directory => [28]
  | .record => [28, 47, 20]
  | .worker mode failed =>
    [28] ++ (if durable mode then [47] else []) ++
      if failed then [] else [106, 111, 115, 124, 131]

def helper (quick restore : Bool) (r : Replies) : Case :=
  ⟨body_helper, CommitMir.helper, driver quick restore r, path quick restore r.route,
    ⟨.result r.route.failed, replies r.route, drops r.route,
      if quick then [(1, 11, .scalar 1)] else []⟩⟩

def latch : Cell := .fields (put blank 0 (.variant 1))

def armed : Case :=
  ⟨body_armLatch, FinishMir.armLatch, ⟨blank, blank⟩, [], ⟨latch, [], [], []⟩⟩

def latched (failed : Bool) : Case :=
  ⟨body_latched, FinishMir.latched, ⟨blank, put (returns [(2, failed)]) 1 armed.expected.result⟩,
    [digit (!failed), digit failed],
    ⟨.result failed, [(2, failed)], if failed then [3] else [], []⟩⟩

def disarm : Case :=
  ⟨body_disarmLatch, FinishMir.disarmLatch, ⟨put blank 1 latch, blank⟩, [],
    ⟨.plain, [], [1, 1], [(1, 0, .variant 0)]⟩⟩

def release (failed : Bool) : Case :=
  let receiver := if failed then latch else .fields (put blank 0 (.variant 0))
  ⟨body_latchDrop, FinishMir.latchDrop, ⟨put blank 1 receiver, blank⟩, [digit failed],
    ⟨.plain, [], if failed then [5] else [], []⟩⟩

def invalidate : Case :=
  ⟨body_invalidate, FinishMir.invalidate,
    ⟨blank, put (returns [(0, false)]) 2 (.fields blank)⟩, [],
    ⟨.plain, [(0, false)], [6], [(6, 1, .invalidated)]⟩⟩

def checked (failed : Bool) : Case :=
  ⟨body_checkedCommit, FinishMir.checkedCommit, ⟨put blank 1 (.fields blank), fun
    | 0 => .scalar 0
    | 3 => .result false
    | 6 => .scalar 1
    | 18 => .result failed
    | _ => .plain⟩, [0, 1],
    ⟨.result failed, [(3, false), (18, failed)], [10, 1], [(1, 7, .scalar 1)]⟩⟩

def outer (failed : Bool) : Case :=
  ⟨body_commit, FinishMir.commit, ⟨blank, returns [(0, failed)]⟩, [],
    ⟨.result failed, [(0, failed)], [], []⟩⟩

def onDrop (failed : Bool) := if failed then invalidate else disarm

structure Completed (quick restore : Bool) (r : Replies) (s : Stack) : Prop where
  dispatch : (helper quick restore r).Seen s.helper
  latch : (latched r.route.failed).Seen s.latch
  arm : armed.Seen s.arm
  release : (SubmitRun.release r.route.failed).Seen s.release
  action : (onDrop r.route.failed).Seen s.action
  enter : (checked r.route.failed).Seen s.checked
  call : (outer r.route.failed).Seen s.outer

-- A directory error never observes the durability, for example.
-- Recover exactly the decisions and reply that the record determines
-- and allow every value of the unobserved service results.
structure Selected (quick restore : Bool) (stage : Route) (s : Stack) : Prop where
  witness : ∃ r : Replies, r.route = stage ∧ Completed quick restore r s
  every : ∀ r : Replies, r.route = stage → Completed quick restore r s
  unique : ∀ q t r, Completed q t r s → q = quick ∧ t = restore ∧ r.route = stage

def Law :=
  armed.Proven ∧ invalidate.Proven ∧ disarm.Proven ∧
  (∀ failed, (outer failed).Proven ∧ (checked failed).Proven ∧
    (latched failed).Proven ∧ (release failed).Proven) ∧
  (∀ quick restore r, (helper quick restore r).Proven ∧
    (∃ s, Completed quick restore r s) ∧
    ∀ s, Bound quick restore r.route s ↔ Completed quick restore r s) ∧
  ∀ quick restore stage s, Bound quick restore stage s ↔ Selected quick restore stage s

end MVCC.SubmitRun
