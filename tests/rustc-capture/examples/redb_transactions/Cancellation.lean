-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Writers
import ReturnCode

namespace MVCC.Cancellation
open Flow FinishMir Writers
open ReturnCode (invoked)

-- Service inputs before rollback. There is just one I/O failure
-- latch. An implicit drop consults it before deciding to abort.
-- Growth runs only after a drain. none means no resize was needed.
structure Input where
  cause : Cause
  io : Bool
  resize : Option Bool

def Input.expected (r : Input) : End :=
  if r.io then match r.cause with
    | .implicitDrop => .storageDrop
    | why => .cancel why .ioError
  else .cancel r.cause (if r.resize.getD false then .growthError else .clean)

def Input.returns (r : Input) : Option Bool :=
  match r.cause with
  | .implicitDrop => none
  | .poisoned => some true
  | .explicitAbort => some (r.io || r.resize.getD false)

-- panic=abort, no_std. No unwinding or concurrent close. Inspect the
-- result of the common CheckedBackend::check_failure path.
def check (io : Bool) : Option Bool :=
  match (trace checkLatch (if io then [1, 0] else [0])).bind List.getLast? with
  | some (.returned (.op "core::prelude::v1::Err" _)) => some true
  | some (.returned (.op "core::prelude::v1::Ok" _)) => some false
  | _ => none

def growth (resize : Option Bool) :=
  let ds := match resize with
    | none => [0]
    | some failed => [1, Slots.bit failed]
  (trace rollGrowth ds).bind reply

-- Abort marks the database before attempting rollback. On success
-- clear the flag only if the writer found it clear in the first place.
def repairFlag (old failed : Bool) :=
  let ds := if failed then [0] else [1, Slots.bit old]
  (trace repair ds).bind fun log =>
    if invoked log mark.path && invoked log rollback.path then
      some (!invoked log cleared.path)
    else none

structure Rolled where
  result : Rollback
  failed : Bool
  repair : Bool
  pages : List Nat

def revert (old : Bool) (pages : List Nat) (io : Bool) (resize : Option Bool) :=
  let resizeResult := if io then some false else growth resize
  resizeResult.bind fun failedGrowth =>
    let ds := if io then [1] else [0, Slots.bit failedGrowth]
    (trace rollback ds).bind fun log =>
      (reply log).bind fun failed =>
        let drained := invoked log rollPages.path
        let how := if !drained then Rollback.ioError
          else if failed then Rollback.growthError else Rollback.clean
        (repairFlag old failed).bind fun flag =>
          let freed := if drained then FinishCode.drain pages else some []
          freed.map fun xs => Rolled.mk how failed flag xs

-- Keep both causes of commit's forced abort. A leaked open table
-- alone suffices, even with a clear poison flag.
def forced (leak : Leak) (failed : Bool) :=
  let ds := match leak with
    | .openTable => [0, 0, Slots.bit failed]
    | _ => [1, Slots.bit failed]
  trace checkedCommit ds

def outer (leak : Leak) (io failed : Bool) : Cause → Option (List Event)
  | .explicitAbort => trace abort []
  | .poisoned => forced leak failed
  | .implicitDrop => trace dropTx (if io then [0, 0, 1] else [0, 0, 0, Slots.bit failed])

-- Read the actual outer return. A forced abort can forward a
-- rollback error or return TransactionPoisoned. Drop returns unit
-- even if the rollback reports an error.
def returned (failed : Bool) (log : List Event) : Option (Option Bool) :=
  match log.getLast? with
  | some (.returned (.result 0)) => some (some failed)
  | some (.returned (.result 16)) => some (some true)
  | some (.returned (.op "core::prelude::v1::Err" _)) => some (some true)
  | some (.returned (.name "()")) => some none
  | _ => none

structure Report where
  result : End
  response : Option Bool
  repair : Bool
  pages : List Nat

def run (leak : Leak) (old : Bool) (pages : List Nat) (r : Input) :=
  (check r.io).bind fun io =>
    let skip := match r.cause with
      | .implicitDrop => io
      | _ => false
    if skip then
      (outer leak io false r.cause).bind fun log =>
        if invoked log repair.path then none
        else (returned false log).map fun out => Report.mk .storageDrop out old []
    else
      (revert old pages io r.resize).bind fun rolled =>
        (outer leak io rolled.failed r.cause).bind fun log =>
          if invoked log repair.path then
            (returned rolled.failed log).map fun out =>
              Report.mk (.cancel r.cause rolled.result) out rolled.repair rolled.pages
          else none

variable {M : Type}

def Matches (db d : Database M) (w : Draft M) (e : End) (r : Input) :=
  r.expected = e ∧ d.header = db.header ∧ d.invalid = db.invalid ∧
  ∃ pages, returnedPages w e = some pages ∧
    run db.leak db.repair w.allocated r = some ⟨e, r.returns, d.repair, pages⟩

def Legal : End → Prop
  | .cancel .implicitDrop .ioError | .panicDrop => False
  | _ => True

def Law :=
  ∀ M (db : Database M) (w : Draft M) (r : Input),
    Legal r.expected ∧ Matches db (finish db w r.expected) w r.expected r ∧
    Transition db w r.expected

end MVCC.Cancellation
