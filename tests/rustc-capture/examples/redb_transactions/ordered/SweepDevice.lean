-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WorkImage
import SweepRecords

namespace MVCC.SweepDevice
open MirView ControllerPath MirEvidenceTableMir

-- The data vector has one mutable borrow at extend. The durable
-- worker passes that vector to the tracker. The deferred worker
-- consumes it, passing a new singleton array for each item.
inductive Cell where
  | plain
  | number (n : Nat)
  | sizes (a b : Nat)
  | field (i : Nat)
  | allocator
  | callback (deferred : Bool)
  | table (system : Bool)
  | guard
  | choice (i : Option Nat)
  | reply (system failed : Bool) (payload : List Nat)
  | error (system : Bool)
  | vector
  | extra (ids : List Nat)
  | array (i : Nat)
  | iter
  | returned (failed : Bool)

structure Log where
  data : Option (Option Nat × Nat) := none
  system : Option Nat := none
  ids : List Nat := []
  marks : List (List Nat) := []
  drops : List Nat := []

structure State where
  high : Nat
  writes : ReplayDevice.Assignments Cell
  log : Log

def State.locals (s : State) :=
  ReplayDevice.resolve s.writes (fun | 2 => .number s.high | _ => .plain)

def State.put (s : State) (i : Nat) (v : Cell) :=
  { s with writes := (i, v) :: s.writes }

def load (s : State) (p : Place) : Cell :=
  match p.fields with
  | [] | [.deref] => s.locals p.base
  | [.deref, .field i _] => .field i
  | [.field i _] =>
    match s.locals p.base with
    | .sizes a b => .number (if i = 0 then a else b)
    | _ => .plain
  | [.variant k, .field 0 _] =>
    match s.locals p.base with
    | .reply false false _ => .vector
    | .reply true false ids => .extra ids
    | .reply system true _ => .error system
    | .choice (some i) => if k = 1 then .number i else .plain
    | _ => .plain
  | _ => .plain

def read (s : State) : Input → Cell
  | .move p | .copy p => load s p
  | .scalar _ n => .number n
  | .constant _ "transactions::DATA_FREED_TABLE" => .table false
  | .constant _ "transactions::SYSTEM_FREED_TABLE" => .table true
  | .constant _ "transactions::WriteTransaction::process_freed_pages::promoted[0]"
  | .constant _ "transactions::WriteTransaction::process_freed_pages_nondurable::promoted[0]" =>
    .number 8
  | _ => .plain

def scalar (s : State) (a : Input) :=
  match read s a with
  | .number n => some n
  | _ => none

def eval (s : State) : Expr → Cell
  | .use a _ => read s a
  | .borrow _ _ p => load s p
  | .tag p =>
    match load s p with
    | .choice i => .number (Slots.bit i.isSome)
    | .reply _ bad _ => .number (Slots.bit bad)
    | _ => .plain
  | .binary "Eq" a b =>
    match read s a, read s b with
    | .number x, .number y => .number (Slots.bit (x == y))
    | _, _ => .plain
  | .aggregate f _ args =>
    match f, args.map (read s) with
    | "tuple", [.number a, .number b] => .sizes a b
    | "array", [.number n] => .array n
    | "core::prelude::v1::Ok", [_] => .returned false
    | _, [.field 1, .allocator] =>
      if f = TableMir.durableRelease.path then .callback false else .plain
    | _, [.field 1] =>
      if f = TableMir.volatileRelease.path then .callback true else .plain
    | _, _ => .plain
  | _ => .plain

def dataFailure : Option Reclaim.Family → Bool
  | some .data => true
  | _ => false

def systemFailure : Option Reclaim.Family → Bool
  | some .system => true
  | _ => false

structure Replies where
  low : Option Nat
  data : List Nat
  system : List Nat
  failed : Option Reclaim.Family

def service (r : Replies) (s : Log) : String → List Cell → Option (Cell × Log)
  | "tree_store::page_store::base::PageNumber::serialized_size", [] => some (.number 8, s)
  | "transactions::WriteTransaction::page_allocator", [_] => some (.allocator, s)
  | "sync::spin::Mutex::<T>::lock", [.field 6]
  | "core::result::Result::<T, E>::unwrap", [.guard]
  | "core::ops::DerefMut::deref_mut", [.guard] => some (.guard, s)
  | "core::ops::Deref::deref", [.field k] => some (.field k, s)
  | "transaction_tracker::TransactionTracker::oldest_unprocessed_non_durable_commit",
      [.field 0] => some (.choice r.low, s)
  | "core::option::Option::<T>::unwrap_or", [.choice low, .number hi] =>
    some (.number (low.getD hi), s)
  | "tree_store::page_store::page_manager::TransactionalMemory::process_unpersisted_data_freed",
      [.field 1, .number lo, .number hi, .callback true] =>
    some (.vector, { s with data := some (some lo, hi), ids := r.data })
  | "transactions::WriteTransaction::extract_freed_pages",
      [.guard, .table false, .number hi, .callback false] =>
    some (.reply false (dataFailure r.failed) r.data,
      { s with data := some (none, hi), ids := r.data })
  | "transactions::WriteTransaction::extract_freed_pages",
      [.guard, .table true, .number hi, .callback false]
  | "transactions::WriteTransaction::process_freed_pages_nondurable_helper",
      [_, .number hi, .table true] =>
    some (.reply true (systemFailure r.failed) r.system, { s with system := some hi })
  | "core::ops::Try::branch", [.reply system bad ids] => some (.reply system bad ids, s)
  | "core::ops::FromResidual::from_residual", [.error _] => some (.returned true, s)
  | "core::iter::Extend::extend", [.vector, .extra ids] =>
    some (.plain, { s with ids := s.ids ++ ids })
  | "core::iter::IntoIterator::into_iter", [.vector] => some (.iter, s)
  | "core::iter::Iterator::next", [_] =>
    some (.choice s.ids.head?, { s with ids := s.ids.tail })
  | "transaction_tracker::TransactionTracker::mark_non_durable_freed_pages_processed",
      [.field 0, .vector] => some (.plain, { s with marks := s.ids :: s.marks })
  | "transaction_tracker::TransactionTracker::mark_non_durable_freed_pages_processed",
      [.field 0, .array i] => some (.plain, { s with marks := [i] :: s.marks })
  | _, _ => none

def step (r : Replies) (pc : Nat) (op : Instruction) (s : State) : Option State :=
  match op with
  | .statement (.assign ⟨i, []⟩ e) => some (s.put i (eval s e))
  | .statement (.live i) | .statement (.dead i) => some (s.put i .plain)
  | .statement (.mention _) => some s
  | .edge (.call g args i _) => do
    let (v, next) ← service r s.log g.path (args.map (read s))
    some { s.put i v with log := next }
  | .edge (.drop ⟨i, []⟩ _ false) =>
    some { s.put i .plain with log := { s.log with drops := pc :: s.log.drops } }
  | .edge (.switch ..) | .edge (.jump _) | .edge .done => some s
  | _ => none

def device (r : Replies) : MirEval.Device State := ⟨scalar, step r⟩

def begin (hi : Nat) : State := ⟨hi, [], {}⟩

def durable (hi : Nat) (d u : List Nat) (bad : Option Reclaim.Family) : DeviceCall.Request State :=
  let (path, drops) := match bad with
    | none => ([1, 0, 0], [30, 23])
    | some .data => ([1, 1], [25, 26])
    | some .system => ([1, 0, 1], [31, 25, 26])
  ⟨body_durableSweep, TableMir.durableSweep, device ⟨none, d, u, bad⟩, begin hi, path,
    fun s => s.locals 0 = .returned bad.isSome ∧ s.log.data = some (none, hi) ∧
      s.log.system = (if dataFailure bad then none else some hi) ∧
      s.log.marks.reverse = (if bad.isSome then [] else [d ++ u]) ∧ s.log.drops.reverse = drops⟩

def deferred (lo : Option Nat) (hi : Nat) (d u : List Nat) (bad : Bool) :
    DeviceCall.Request State :=
  ⟨body_volatileSweep, TableMir.volatileSweep,
    device ⟨lo, d, u, if bad then some .system else none⟩, begin hi,
    1 :: Slots.bit bad :: (if bad then [] else HorizonDevice.turns (d ++ u)),
    fun s => s.locals 0 = .returned bad ∧ s.log.data = some (some (lo.getD hi), hi) ∧
      s.log.system = some hi ∧
      s.log.marks.reverse = (if bad then [] else (d ++ u).map fun i => [i]) ∧
      s.log.drops.reverse = (if bad then [27] else [20])⟩

def Law :=
  (∀ hi d u bad, DeviceCall.Valid (durable hi d u bad)) ∧
  ∀ lo hi d u bad, DeviceCall.Valid (deferred lo hi d u bad)

end MVCC.SweepDevice
