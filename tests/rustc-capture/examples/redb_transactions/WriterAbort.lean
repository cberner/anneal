-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ControllerRun
import WriterCalls
import Outcome

namespace MVCC.WriterAbort

open Flow MirEvidenceFinishMir Writers

-- Take the created set before iterating, as apply_on_abort does. Even
-- if rollback and then Drop both visit the set, there is only one
-- deallocation for each (savepoint id, transaction id) pair.
abbrev Created := List (Nat × Nat)

def retire : Created → Option Created
  | [] => some []
  | s :: rest =>
    match MirView.turn MirEvidenceSaveMir.body_onAbort 3 [1] with
    | some [_, _, .call 6 _ [.input 2, .field (.field (.result 3) 0) 0,
        .field (.field (.result 3) 0) 1], .stopped 3] =>
      (retire rest).map (s :: ·)
    | _ => none

def drain : List Nat → Option (List Nat)
  | [] => some []
  | p :: rest =>
    (MirView.turn body_rollPages 5 [1]).bind fun log =>
      (drain rest).map fun tail => FinishCode.releaseOne p log ++ tail

-- The page drain can succeed before restoring the old file length
-- fails. In this case return the pages, keep the grown layout and
-- retain the repair flag. A prior I/O failure skips the whole drain.
inductive Op where
  | mark
  | clear
  | close
  | saves
  | pages
  | layout

structure State where
  closed : Bool
  repair : Bool
  restored : Bool
  created : Created
  retired : Created
  privatePages : List Nat
  freed : List Nat

def start (old : Bool) (created : Created) (pages : List Nat) : State :=
  ⟨false, old, false, created, [], pages, []⟩

def perform (s : State) : Op → Option State
  | .mark => some { s with repair := true }
  | .clear => some { s with repair := false }
  | .close => some { s with closed := true }
  | .saves => (retire s.created).map fun ids =>
    { s with created := [], retired := s.retired ++ ids }
  | .pages => (drain s.privatePages).map fun xs =>
    { s with privatePages := [], freed := s.freed ++ xs }
  | .layout => some { s with restored := true }

def execute (s : State) : List Op → Option State
  | [] => some s
  | op :: ops => (perform s op).bind fun next => execute next ops

-- Substitute each call *at its actual site*. The directory close and
-- savepoint cleanup are separate from the fallible storage actions.
def operations (inside : List Op) (e : Event) : List Op :=
  match e with
  | .call _ "transactions::SavepointTransactionState::apply_on_abort" _ => [.saves]
  | .call _ "tree_store::table_tree::TableTreeMut::clear_root_updates_and_close" _ =>
    [.close]
  | .call _ "tree_store::page_store::page_manager::PageAllocator::rollback_all" _ =>
    [.pages]
  | .call _ "tree_store::page_store::header::DatabaseHeader::set_layout" _ =>
    [.layout]
  | .call _ "tree_store::page_store::page_manager::TransactionalMemory::mark_needs_repair" _ =>
    [.mark]
  | .call _ "tree_store::page_store::page_manager::TransactionalMemory::clear_needs_repair" _ =>
    [.clear]
  | .call _ "transactions::WriteTransaction::abort_inner_impl" _
  | .call _ "transactions::WriteTransaction::abort_inner" _
  | .call _ "tree_store::page_store::page_manager::TransactionalMemory::rollback_growth" _ =>
    inside
  | _ => []

def logs (b : MirView.Body) (ds : List Nat) (inside : List Op) :=
  (MirView.trace b ds).map (List.flatMap (operations inside))

def completed := logs body_dropTx [1] []

def growth (resize : Option Bool) :=
  logs body_rollGrowth
    (match resize with | none => [0] | some failure => [1, Slots.bit failure]) []

def undo (old io : Bool) (resize : Option Bool) :=
  let failed := resize.getD false
  let ds := if io then [1] else [0, Slots.bit failed]
  let flag := if io || failed then [0] else [1, Slots.bit old]
  let more := if io then some [] else growth resize
  more.bind fun action =>
    (logs body_rollback ds action).bind fun inner => logs body_repair flag inner

def outer (leak : Leak) (r : Cancellation.Input) :=
  let failed := Slots.bit (r.io || r.resize.getD false)
  match r.cause with
  | .explicitAbort => MirView.trace body_abort []
  | .poisoned => MirView.trace body_checkedCommit
      (match leak with | .openTable => [0, 0, failed] | _ => [1, failed])
  | .implicitDrop => MirView.trace body_dropTx
      (if r.io then [0, 0, 1] else [0, 0, 0, failed])

def expand (inner cleanup : List Op) : Event → List Op
  | .drop (.input 1) => cleanup
  | e => operations inner e

def run (leak : Leak) (old : Bool) (created : Created) (pages : List Nat)
    (r : Cancellation.Input) :=
  (outer leak r).bind fun log =>
    (undo old r.io r.resize).bind fun inner =>
      completed.bind fun cleanup =>
        execute (start old created pages) (log.flatMap (expand inner cleanup))

def after (old : Bool) (created : Created) (pages : List Nat) (r : Cancellation.Input) :=
  let resized := !r.io && r.resize.isSome && !r.resize.getD false
  State.mk true (old || mustRepair r.expected) resized [] created
    (if r.io then pages else []) (if r.io then [] else pages)

def Law :=
  completed = some [.saves] ∧
  (∀ created, retire created = some created) ∧
  (∀ pages, drain pages = some pages) ∧
  ∀ (M : Type) (db : Database M) (w : Draft M) (created : Created)
      (r : Cancellation.Input),
    let next := finish db w r.expected
    let result := after db.repair created w.allocated r
    run db.leak db.repair created w.allocated r = some result ∧
    next.header = db.header ∧ next.writer = none ∧ next.repair = result.repair ∧
    returnedPages w r.expected = some result.freed ∧
    Cancellation.run db.leak db.repair w.allocated r =
      some ⟨r.expected, r.returns, result.repair, result.freed⟩

end MVCC.WriterAbort
