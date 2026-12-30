-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeviceCall
import SaveCode
import Pins

namespace MVCC.SaveName
open MirView ControllerPath DeviceCall MirEvidenceSaveMir Reclaim

-- Start both counters at zero and count every allocation, without
-- restoring a saved counter. A name in Saves is the local id.
-- Insertion takes the new public id and the old local id.
inductive Cell where
  | plain
  | raw (n : Nat)
  | localId (n : Nat)
  | increment (n : Nat)
  | registration (localId tx : Nat)
  | pair (publicId localId : Nat)
  | mutex
  | locked
  | tracker
  | entries
  | previous (occupied : Bool)

inductive Event where
  | locked
  | advance (publicId : Nat)
  | register (publicId tx : Nat)
  | bump (localId : Nat)
  | insert (publicId localId tx : Nat)
  | unlocked

structure State where
  initial : Nat → Cell
  writes : ReplayDevice.Assignments Cell
  publicId : Nat
  localId : Nat
  events : List Event
  due : Prop

def State.get (s : State) := ReplayDevice.resolve s.writes s.initial
def State.put (s : State) (i : Nat) (v : Cell) := { s with writes := (i, v) :: s.writes }
def State.note (s : State) (e : Event) := { s with events := e :: s.events }

def load (s : State) (p : Place) : Cell :=
  match p.fields, s.get p.base with
  | [], v | [.deref], v => v
  | [.deref, .field 0 _], .mutex => .mutex
  | [.deref, .field 0 _], .tracker => .raw s.publicId
  | [.deref, .field 1 _], .tracker => .localId s.localId
  | [.deref, .field 6 _], .tracker => .entries
  | [.field 0 _], .localId n => .raw n
  | _, _ => .plain

def read (s : State) : Input → Cell
  | .move p | .copy p => load s p
  | .scalar _ n => .raw n
  | _ => .plain

def scalar (s : State) (a : Input) : Option Nat :=
  match read s a with
  | .raw n => some n
  | _ => none

def eval (s : State) : Expr → Cell
  | .use a _ => read s a
  | .borrow _ _ p => load s p
  | .aggregate "transaction_tracker::LocalSavepointId" _ [a] =>
    match read s a with
    | .raw n => .localId n
    | _ => .plain
  | .aggregate "transaction_tracker::SavepointRegistration" _ [a, b] =>
    match read s a, read s b with
    | .localId n, .raw t => .registration n t
    | _, _ => .plain
  | .aggregate "tuple" _ [a, b] =>
    match read s a, read s b with
    | .raw id, .localId n => .pair id n
    | _, _ => .plain
  | _ => .plain

def service (occupied : Bool) (s : State) (i : Nat) : String → List Cell → Option State
  | "sync::spin::Mutex::<T>::lock", [.mutex] => some ((s.put i .locked).note .locked)
  | "core::result::Result::<T, E>::unwrap", [.locked] => some (s.put i .locked)
  | "core::ops::Deref::deref", [.locked]
  | "core::ops::DerefMut::deref_mut", [.locked] => some (s.put i .tracker)
  | "transaction_tracker::SavepointId::next", [.raw n] =>
    some { s.put i (.raw (n + 1)) with due := s.due ∧ n < 18446744073709551615 }
  | "transaction_tracker::State::register_savepoint", [.tracker, .raw id, .raw tx] =>
    some ((s.put i (.localId s.localId)).note (.register id tx))
  | "core::num::<impl u64>::checked_add", [.raw n, .raw 1] =>
    some { s.put i (.increment (n + 1)) with due := s.due ∧ n < 18446744073709551615 }
  | "core::option::Option::<T>::unwrap", [.increment n] => some (s.put i (.raw n))
  | "alloc::collections::BTreeMap::<K, V, A>::insert",
      [.entries, .raw id, .registration n tx] =>
    some ((s.put i (.previous occupied)).note (.insert id n tx))
  | "core::option::Option::<T>::is_none", [.previous old] =>
    some (s.put i (.raw (Slots.bit (!old))))
  | _, _ => none

def step (occupied : Bool) (_ : Nat) (op : Instruction) (s : State) : Option State :=
  match op with
  | .statement (.assign ⟨i, []⟩ x) => some (s.put i (eval s x))
  | .statement (.assign ⟨i, [.deref, .field k _]⟩ x) =>
    match s.get i, k, eval s x with
    | .tracker, 0, .raw id => some ({ s with publicId := id }.note (.advance id))
    | .tracker, 1, .localId n => some ({ s with localId := n }.note (.bump n))
    | _, _, _ => none
  | .statement (.live i) | .statement (.dead i) => some (s.put i .plain)
  | .edge (.call f args i _) => service occupied s i f.path (args.map (read s))
  | .edge (.drop ⟨3, []⟩ _ false) =>
    match s.get 3 with
    | .locked => some ((s.put 3 .plain).note .unlocked)
    | _ => none
  | .edge .done | .edge (.switch ..) => some s
  | _ => none

def outer (n tx : Nat) : Request State :=
  let args : Nat → Cell
    | 1 => .mutex
    | 2 => .raw tx
    | _ => .plain
  ⟨body_addEntry, SaveMir.addEntry, ⟨scalar, step false⟩, ⟨args, [], n, n, [], True⟩, [],
    fun s => s.get 0 = .pair (n + 1) n ∧ s.publicId = n + 1 ∧ s.due ∧
      s.events.reverse = [.locked, .advance (n + 1), .register (n + 1) tx, .unlocked]⟩

def inner (n tx : Nat) (occupied : Bool) : Request State :=
  let args : Nat → Cell
    | 1 => .tracker
    | 2 => .raw (n + 1)
    | 3 => .raw tx
    | _ => .plain
  ⟨body_newEntry, SaveMir.newEntry, ⟨scalar, step occupied⟩, ⟨args, [], n + 1, n, [], True⟩, [1],
    fun s => s.get 0 = .localId n ∧ s.localId = n + 1 ∧ s.due ∧
      s.events.reverse = [.bump (n + 1), .insert (n + 1) n tx]⟩

def Assigned (n tx : Nat) :=
  Valid (outer n tx) ∧ Valid (inner n tx false) ∧
  ∀ M (i : Invocation M State), ¬Started (inner n tx true) i

def Law :=
  ∀ M (s : Saves M) tx, s.Ordered → s.next < 18446744073709551615 →
    Assigned s.next tx ∧ ∀ p, p ∈ s.live → p.name + 1 ≠ s.next + 1

end MVCC.SaveName
