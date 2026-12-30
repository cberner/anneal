-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HorizonFrames
import DeviceCall

namespace MVCC.HorizonDevice
open MirView ControllerPath MirEvidenceHorizonMir

inductive Cell where
  | plain
  | field (index : Nat)
  | number (n : Nat)
  | option (id : Option Nat)
  | result (id : Option Nat)
  | batch (ids : List Nat)
  | lock
  | guard
  | iter

structure Log where
  remaining : List Nat
  probes : List Nat
  removed : List Nat

structure State where
  input : Cell
  writes : ReplayDevice.Assignments Cell
  log : Log

def begin (input := Cell.plain) : State := ⟨input, [], ⟨[], [], []⟩⟩

def State.locals (s : State) :=
  ReplayDevice.resolve s.writes (fun | 2 => s.input | _ => .plain)

def State.put (s : State) (i : Nat) (v : Cell) :=
  { s with writes := (i, v) :: s.writes }

def load (s : State) (p : Place) : Cell :=
  match p.fields with
  | [] | [.deref] => s.locals p.base
  | [.deref, .field i _] => .field i
  | [.variant 1, .field 0 _] =>
    match s.locals p.base with
    | .option (some n) => .number n
    | _ => .plain
  | _ => .plain

def read (s : State) : Input → Cell
  | .move p | .copy p => load s p
  | .scalar _ n => .number n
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
    | .option v => .number (Slots.bit v.isSome)
    | _ => .plain
  | .aggregate "core::prelude::v1::None" _ [] => .option none
  | .aggregate "core::prelude::v1::Some" _ [a] => .option (scalar s a)
  | .aggregate "core::prelude::v1::Ok" _ [a] =>
    match read s a with
    | .option v => .result v
    | _ => .plain
  | _ => .plain

-- The guard protects three different collections. Read the receiver
-- field on each access. The collection service advances the single
-- iterator. PendingScan checks its origin and the guard on every turn.
structure Tracker where
  pins : List Nat := []
  pending : List Nat := []
  work : List Nat := []

def service (t : Tracker) (s : Log) : String → List Cell → Option (Cell × Log)
  | "sync::spin::Mutex::<T>::lock", [.field 0] => some (.lock, s)
  | "core::result::Result::<T, E>::unwrap", [.lock] => some (.guard, s)
  | "core::ops::Deref::deref", [_] | "core::ops::DerefMut::deref_mut", [_] =>
    some (.guard, s)
  | "alloc::collections::BTreeMap::<K, V, A>::keys", [.field 2] =>
    some (.iter, { s with remaining := t.pins })
  | "alloc::collections::BTreeSet::<T, A>::iter", [.field 9] =>
    some (.iter, { s with remaining := t.work })
  | "core::iter::IntoIterator::into_iter", [.iter] => some (.iter, s)
  | "core::iter::IntoIterator::into_iter", [.batch ids] =>
    some (.iter, { s with remaining := ids })
  | "core::iter::Iterator::next", [_] =>
    some (.option s.remaining.head?, { s with remaining := s.remaining.tail })
  | "core::option::Option::<&T>::copied", [.option i] => some (.option i, s)
  | "alloc::collections::BTreeMap::<K, V, A>::contains_key", [.field 8, .number i] =>
    some (.number (Slots.bit (t.pending.contains i)), { s with probes := i :: s.probes })
  | "alloc::collections::BTreeSet::<T, A>::contains", [.field 9, .number i] =>
    some (.number (Slots.bit (t.work.contains i)), { s with probes := i :: s.probes })
  | "alloc::collections::BTreeSet::<T, A>::remove", [.field 9, .number i] =>
    some (.plain, { s with removed := i :: s.removed })
  | "db::ConcurrencyMode::is_multi_process_writable", [.field 4] => some (.number 0, s)
  | "transaction_tracker::TransactionId::next", [.number i] => some (.number (i+1), s)
  | _, _ => none

def step (t : Tracker) (_ : Nat) (op : Instruction) (s : State) : Option State :=
  match op with
  | .statement (.assign ⟨i, []⟩ e) => some (s.put i (eval s e))
  | .statement (.live i) | .statement (.dead i) => some (s.put i .plain)
  | .statement (.mention _) => some s
  | .edge (.call g args i _) => do
    let (v, next) ← service t s.log g.path (args.map (read s))
    some { s.put i v with log := next }
  | .edge (.drop ⟨i, []⟩ _ false) => some (s.put i .plain)
  | .edge (.switch ..) | .edge (.jump _) | .edge .done => some s
  | _ => none

def device (t : Tracker) : MirEval.Device State := ⟨scalar, step t⟩

abbrev Request := DeviceCall.Request State

def oldest (xs : List Nat) : Request :=
  ⟨body_oldest, HorizonMir.oldest, device { pins := xs }, begin .plain, [],
    fun s => s.locals 0 = .option xs.head? ∧ s.log.remaining = xs.tail⟩

def work (xs : List Nat) : Request :=
  ⟨body_oldWork, HorizonMir.oldWork, device { work := xs }, begin .plain, [],
    fun s => s.locals 0 = .option xs.head? ∧ s.log.remaining = xs.tail⟩

def active (id : Option Nat) : Request :=
  ⟨body_active, HorizonMir.active, device {}, begin (.option id), [0],
    fun s => s.locals 0 = .result id⟩

def member (xs : List Nat) (id : Nat) : Request :=
  ⟨body_pendingWork, HorizonMir.pendingWork, device { work := xs }, begin (.number id), [],
    fun s => s.locals 0 = .number (Slots.bit (xs.contains id)) ∧ s.log.probes = [id]⟩

def advance : Reclaim.Phase → Nat → Request
  | .deferred _, i => ⟨body_volatileNext, HorizonMir.volatileNext, device {},
      begin (.number i), [], fun s => s.locals 0 = .number (i+1)⟩
  | .durable _, i => ⟨body_durableNext, HorizonMir.durableNext, device {},
      begin (.number i), [], fun s => s.locals 0 = .number (i+1)⟩
  | .after _, i => ⟨body_afterNext, HorizonMir.afterNext, device {},
      begin (.number i), [], fun s => s.locals 0 = .number (i+1)⟩

def visits (ks : List Nat) : List Nat → List Nat
  | [] => []
  | i :: xs => i :: (if ks.contains i then [] else visits ks xs)

def pending (ks xs : List Nat) : Request :=
  ⟨body_oldPending, HorizonMir.oldPending, device { pins := xs, pending := ks },
    begin .plain, PendingScan.path ks xs, fun s =>
      s.locals 0 = .option (PendingScan.first ks xs) ∧ s.log.probes = (visits ks xs).reverse⟩

def turns : List Nat → List Nat
  | [] => [0]
  | _ :: xs => 1 :: turns xs

def mark (ids : List Nat) : Request :=
  ⟨body_markWork, HorizonMir.markWork, device {}, begin (.batch ids), turns ids,
    fun s => s.log.removed = ids.reverse ∧ s.log.remaining = []⟩

structure Law : Prop where
  pins : ∀ xs, DeviceCall.Valid (oldest xs)
  work : ∀ xs, DeviceCall.Valid (HorizonDevice.work xs)
  active : ∀ i, DeviceCall.Valid (HorizonDevice.active i)
  member : ∀ xs i, DeviceCall.Valid (HorizonDevice.member xs i)
  advance : ∀ p i, DeviceCall.Valid (HorizonDevice.advance p i)
  pending : ∀ ks xs, DeviceCall.Valid (HorizonDevice.pending ks xs)
  mark : ∀ ids, DeviceCall.Valid (HorizonDevice.mark ids)

end MVCC.HorizonDevice
