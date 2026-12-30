-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UndoRun
import CancelCalls

namespace MVCC.CancelRun
open MirEvidenceFinishMir Writers TagRun TypedCalls

def abort (failed : Bool) : Case :=
  ⟨body_abort, FinishMir.abort,
    ⟨put blank 1 (.fields blank), returns [(0, failed)]⟩, [],
    ⟨.result failed, [(0, failed)], [1], [(1, 7, .scalar 1)]⟩⟩

-- is_poisoned short-circuits the open-table check. Otherwise follow
-- the failing emptiness test and release its lock before abort.
def forced (table failed : Bool) : Case :=
  let log := if table then [(3, false), (11, failed)] else [(11, failed)]
  let tests := if table then [0, 0] else [1]
  ⟨body_checkedCommit, FinishMir.checkedCommit, ⟨put blank 1 (.fields blank), fun
    | 0 => .scalar (digit (!table))
    | 3 => .result false
    | 6 => .scalar 0
    | 11 => .result failed
    | _ => .plain⟩, tests ++ [digit failed],
    ⟨.result true, log, if table then [10, 1] else [1], [(1, 7, .scalar 1)]⟩⟩

-- An explicit call has already stored completed. Drop then reaches
-- savepoint cleanup without checking storage or calling abort again.
-- An implicit drop checks storage before rolling back. A previous
-- failure closes the root lock and skips the allocator entirely.
def dropped (completed io failed : Bool) : Case :=
  let args := put blank 1 (.fields (put blank 7 (.scalar (digit completed))))
  let path := if completed then [1] else if io then [0, 0, 1] else [0, 0, 0, digit failed]
  let log := if completed then [] else if io then [(10, false)] else [(16, failed)]
  let drops := if completed then [] else if io then [17] else if failed then [23] else []
  ⟨body_dropTx, FinishMir.dropTx, ⟨args, fun
    | 2 => .scalar 0
    | 8 => .scalar (digit io)
    | 10 | 22 => .result false
    | 16 => .result failed
    | _ => .plain⟩, path, ⟨.plain, log ++ [(22, false)], drops ++ [28], []⟩⟩

def openTable : Leak → Bool
  | .openTable => true
  | _ => false

def enter (leak : Leak) (r : Cancellation.Input) : Case :=
  match r.cause with
  | .explicitAbort => abort (CancelCalls.failed r)
  | .poisoned => forced (openTable leak) (CancelCalls.failed r)
  | .implicitDrop => dropped false r.io (CancelCalls.failed r)

def exit (r : Cancellation.Input) : Case :=
  match r.cause with
  | .implicitDrop => UndoRun.checkLatch r.io
  | _ => dropped true false false

def Nested (old : Bool) (ps : List Nat) (r : Cancellation.Input)
    (u : Option UndoCalls.Stack) :=
  match CancelCalls.skip r, u with
  | true, none => True
  | false, some s => UndoRun.Completed old r.io r.resize ps s
  | _, _ => False

structure Completed (leak : Leak) (old : Bool) (ps : List Nat)
    (r : Cancellation.Input) (s : CancelCalls.Stack) : Prop where
  called : (enter leak r).Seen s.outer
  dropped : (exit r).Seen s.exit
  cleanup : Nested old ps r s.undo

def Law :=
  (∀ leak r, (enter leak r).Proven ∧ (exit r).Proven) ∧
  ∀ leak old ps r s, CancelCalls.Bound leak old ps r s ↔ Completed leak old ps r s

end MVCC.CancelRun
