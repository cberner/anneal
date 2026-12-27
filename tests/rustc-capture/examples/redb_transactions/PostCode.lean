-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnCode

namespace MVCC.ReturnCode
open Flow CommitCode CommitMir

-- The tracker can fail while acquiring the header or pinning the
-- first reference to an id. A successful call can record a work hint.
inductive Pin where
  | lock
  | add
  | done

def Pin.failed : Pin → Bool
  | .done => false
  | _ => true

def Pin.log (pin : Pin) (more : Bool) :=
  match pin with
  | .lock => trace PublishMir.register [1]
  | .add => trace PublishMir.register [0, 1]
  | .done => registered more

def Pin.run (pin : Pin) (more : Bool) := (pin.log more).bind reply

-- The ordinary caller passes literal true when data retirements
-- exist. Otherwise the fifth argument comes from the system store's
-- successful reply. There is no independent choice in the callee.
def work (data system : Bool) : Option Bool :=
  let ds := [0, 0, 0, 0, 0, 0, 0, Slots.bit data, 0]
  match sectionEvents volatileCommit 0 74 ds [71] with
  | some [.call 71 _ [_, _, _, _, .lit 1], .stopped 74] => some true
  | some [.call 71 _ [_, _, _, _,
      .field (.op "tuple" [_, .field (.result 35) 0]) 1], .stopped 74] => some system
  | _ => none

-- These errors all follow a successful primary publication. Only
-- the last two arms below can have reached the second memory call.
inductive After where
  | flush
  | store
  | checksum
  | barrier
  | registered (failed : Bool)

def After.report : After → Report
  | .barrier => ⟨some .deferred, false, false, true⟩
  | .registered failed => ⟨some .deferred, false, true, failed⟩
  | _ => before

def After.ds : After → List Nat
  | .flush => [1, 1]
  | .store => [0, 1, 0]
  | .checksum => [0, 0, 1, 0]
  | .barrier => [0, 0, 0, 1]
  | .registered failed => [0, 0, 0, 0, Slots.bit failed]

def afterChecks (bounded : Bool) :=
  [Event.branch (.op "Ne" [.input 4, .name "core::num::<impl u64>::MAX"])
    (Slots.bit bounded), tried 16 15]

def old := [arm 16 0, .branch (.lit 1) 1, tried 25 24]
def stored := old ++ [arm 25 0, tried 30 74]
def checksums := stored ++ [arm 30 0, tried 35 75]
def second := checksums ++ [arm 35 0, tried 47 46]
def reservedId := second ++ [arm 47 0,
  .call 52 "transaction_tracker::TransactionTracker::reserve_transaction_id"
    [.result 77, .result 0, member 1 4], tried 56 55]

def After.path : After → List Event
  | .flush => old ++
    [arm 25 1, errorExit 28 25, .branch (.lit 1) 1, .returned (.result 28)]
  | .store => stored ++
    [arm 30 1, errorExit 33 30, .branch (.lit 0) 0, .returned (.result 33)]
  | .checksum => checksums ++
    [arm 35 1, errorExit 38 35, .branch (.lit 0) 0, .returned (.result 38)]
  | .barrier => second ++ [arm 47 1, errorExit 50 47, .returned (.result 50)]
  | .registered true => reservedId ++ [arm 56 1, errorExit 59 56, .returned (.result 59)]
  | .registered false => reservedId ++ [arm 56 0, returnedUnit]

def extractError (bounded : Bool) := trace epilogue [Slots.bit bounded, 1, 1]

def PostLaw :=
  (∀ (pin : Pin) more, pin.run more = some pin.failed) ∧
  (∀ data system, work data system = some (data || system)) ∧
  (∀ data system, (work data system).bind Pin.done.log = registered (data || system)) ∧
  ∀ bounded,
    (extractError bounded).map (List.filter (control [])) =
      some (afterChecks bounded ++ [arm 16 1, errorExit 20 16, .branch (.lit 1) 1,
        .returned (.result 20)]) ∧
    (extractError bounded).bind inspect = some before ∧
    (afterSweep bounded [] none [1]).map (List.filter (control [])) =
      some (afterChecks bounded ++
        [arm 16 0, .branch (.lit 0) 0, .branch (.lit 1) 1, returnedUnit]) ∧
    (afterSweep bounded [] none [1]).bind inspect = some ⟨none, false, false, false⟩ ∧
    ∀ p ps (a : After),
      let log := afterSweep bounded (p :: ps) none a.ds
      log.map (List.filter (control [52])) = some (afterChecks bounded ++ a.path) ∧
      log.bind inspect = some a.report

-- Follow the caller through the latch. Read which result it tests,
-- whether it drops the armed latch, the invalidation store, and the
-- result passed back through commit_with to the outermost return.
def latchDrop (armed : Bool) : Option Bool :=
  let path := trace FinishMir.latchDrop [Slots.bit armed]
  path.bind fun log =>
    if invoked log FinishMir.invalidate.path then
      (trace FinishMir.invalidate []).map fun ops => ops.any fun e =>
        match e with
        | .store (.field (.result 2) 1)
            (.op "tree_store::page_store::page_manager::AllocatorState::Invalidated" []) =>
          true
        | _ => false
    else some false

def latch (failed : Bool) : Option (Bool × Bool) :=
  let ext := events FinishMir.commit [] [0]
  let inner := events FinishMir.checkedCommit [0, 1] [18]
  let guard := trace FinishMir.latched [Slots.bit (!failed), Slots.bit failed]
  match ext, inner, guard with
  | some [.call 0 _ [.input 1, _], .returned (.result 0)],
    some [.store (.field (.input 1) 7) (.lit 1), .call 18 _ [.input 1, .input 2],
          .returned (.result 18)],
    some [_, _, .call 2 _ [.input 1, .input 2], .call 3 _ [.result 2],
          .branch (.result 3) 0, .branch (.lit 1) 1, .drop (.result 1),
          .returned (.result 2)] =>
    (latchDrop true).map fun invalid => (true, invalid)
  | some [.call 0 _ [.input 1, _], .returned (.result 0)],
    some [.store (.field (.input 1) 7) (.lit 1), .call 18 _ [.input 1, .input 2],
          .returned (.result 18)],
    some [_, _, .call 2 _ [.input 1, .input 2], .call 3 _ [.result 2],
          .branch (.result 3) 1, .call 5 _ [.result 1], .branch (.lit 0) 0,
          .returned (.result 2)] =>
    (latchDrop false).map fun invalid => (false, invalid)
  | _, _, _ => none

def answer (log : List Event) : Option (Option Durability × Bool × Bool) :=
  (reply log).bind fun err =>
    (latch err).map fun out => (target log, out)

def AnswerLaw :=
  (∀ failed, latch failed = some (failed, failed)) ∧
  ∀ repair restore,
    (selectCalls [Slots.bit repair, 0, Slots.bit restore, 1]).bind answer =
      some (none, true, true) ∧
    (selectCalls [Slots.bit repair, 0, Slots.bit restore, 0, 1, 1, 1, 1]).bind answer =
      some (none, true, true) ∧
    ∀ mode failed,
      (caller mode repair restore false false failed).bind answer =
        some (some mode, failed, failed)

def Law := EarlyLaw ∧ DirectLaw ∧ LaterLaw ∧ PostLaw ∧ AnswerLaw

end MVCC.ReturnCode
