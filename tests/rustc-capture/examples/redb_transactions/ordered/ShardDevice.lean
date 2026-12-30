-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ShardIndex
import ShardFrames

namespace MVCC.ShardDevice
open ControllerPath DeviceCall MirView MirEvidenceOwnershipMir

-- Only one bit of the loaded word can influence the worker. Read
-- that bit at the supplied atomic load. Check the address and mask
-- used for the test and any fetch_or against the index computation.
structure Reply where
  word : Nat
  mask : Nat
  shard : Nat
  bit : Bool
  member : Bool

inductive Cell where
  | plain
  | number (n : Nat)
  | owner
  | array
  | address (w : Nat)
  | loaded (w : Nat)
  | pair (w k : Nat)
  | bounds (fits : Prop)
  | tested (set : Bool)
  | acquire
  | acqRel
  | mutex (n : Nat)
  | success (n : Nat)
  | guard (n : Nat)
  | set (n : Nat)

inductive Event where
  | bit (page : Nat)
  | load (word : Nat)
  | test (word mask : Nat)
  | mark (word mask : Nat)
  | shard (page : Nat)
  | lock (index : Nat)
  | probe (index page : Nat)
  | insert (index page : Nat)
  | remove (index page : Nat)
  | unlock (index : Nat)

structure State where
  page : Nat
  writes : ReplayDevice.Assignments Cell
  events : List Event
  due : Prop

def State.locals (s : State) :=
  ReplayDevice.resolve s.writes (fun | 1 => .owner | 2 => .number s.page | _ => .plain)

def State.put (s : State) (i : Nat) (v : Cell) := { s with writes := (i, v) :: s.writes }
def State.emit (s : State) (e : Event) := { s with events := e :: s.events }

def load (s : State) (p : Place) :=
  match p.fields, s.locals p.base with
  | [], v | [.deref], v => v
  | [.field 0 _], .pair w _ => .number w
  | [.field 1 _], .pair _ k => .number k
  | [.deref, .field 1 _], .owner => .array
  | [.field 0 _, .field 0 _], .array => .array
  | [.deref, .index j], .array =>
    match s.locals j with
    | .number w => .address w
    | _ => .plain
  | _, _ => Cell.plain

def read (s : State) : Input → Cell
  | .move p | .copy p => load s p
  | .scalar _ n => .number n
  | _ => .plain

def scalar (s : State) (a : Input) : Option Nat :=
  match read s a with
  | .bounds _ => some 1
  | .number n => some n
  | _ => none

def eval (s : State) : Expr → Cell
  | .use a _ | .cast "Transmute" a _ => read s a
  | .borrow _ _ p | .rawPtr "FakeForPtrMetadata" p => load s p
  | .unary "PtrMetadata" a =>
    match read s a with
    | .array => .number 256
    | _ => .plain
  | .binary "Lt" a b =>
    match read s a, read s b with
    | .number x, .number y => .bounds (x < y)
    | _, _ => .plain
  | .binary "Eq" a b =>
    match read s a, read s b with
    | .tested flag, .number 0 => .number (Slots.bit (!flag))
    | _, _ => .plain
  | .aggregate "core::sync::atomic::Ordering::Acquire" _ [] => .acquire
  | .aggregate "core::sync::atomic::Ordering::AcqRel" _ [] => .acqRel
  | _ => .plain

def call (r : Reply) (s : State) (i : Nat) : String → List Cell → Option State
  | "tree_store::page_store::page_manager::UncommittedPages::filter_bit", [.number p] =>
    some ((s.emit (.bit p)).put i (.pair r.word r.mask))
  | "core::sync::atomic::Atomic::<usize>::load", [.address w, .acquire] =>
    some ((s.emit (.load w)).put i (.loaded w))
  | "core::sync::atomic::Atomic::<usize>::fetch_or", [.address w, .number k, .acqRel] =>
    some ((s.emit (.mark w k)).put i .plain)
  | "tree_store::page_store::page_manager::UncommittedPages::shard", [.owner, .number p] =>
    some ((s.emit (.shard p)).put i (.mutex r.shard))
  | "sync::spin::Mutex::<T>::lock", [.mutex n] =>
    some ((s.emit (.lock n)).put i (.success n))
  | "core::result::Result::<T, E>::unwrap", [.success n] => some (s.put i (.guard n))
  | "core::ops::Deref::deref", [.guard n]
  | "core::ops::DerefMut::deref_mut", [.guard n] => some (s.put i (.set n))
  | "alloc::collections::BTreeSet::<T, A>::contains", [.set n, .number p] =>
    some ((s.emit (.probe n p)).put i (.number (Slots.bit r.member)))
  | "alloc::collections::BTreeSet::<T, A>::insert", [.set n, .number p] =>
    some ((s.emit (.insert n p)).put i (.number (Slots.bit (!r.member))))
  | "alloc::collections::BTreeSet::<T, A>::remove", [.set n, .number p] =>
    some ((s.emit (.remove n p)).put i (.number (Slots.bit r.member)))
  | _, _ => none

def step (r : Reply) (_ : Nat) (op : Instruction) (s : State) : Option State :=
  match op with
  | .statement (.assign ⟨i, []⟩ (.binary "BitAnd" a b)) =>
    match read s a, read s b with
    | .loaded w, .number k => some ((s.emit (.test w k)).put i (.tested r.bit))
    | _, _ => none
  | .statement (.assign ⟨i, []⟩ e) => some (s.put i (eval s e))
  | .statement (.live i) | .statement (.dead i) => some (s.put i .plain)
  | .statement (.mention _) => some s
  | .edge (.call f args i _) => call r s i f.path (args.map (read s))
  | .edge (.check a _ _ _ _) =>
    match read s a with
    | .bounds fits => some { s with due := s.due ∧ fits }
    | _ => none
  | .edge (.drop p _ _) =>
    match load s p with
    | .guard n => some (s.emit (.unlock n))
    | _ => none
  | .edge (.switch ..) | .edge (.jump _) | .edge .done => some s
  | _ => none

def device (r : Reply) : MirEval.Device State := ⟨scalar, step r⟩

def reply (x : Shards.State) (p : Nat) : Reply :=
  ⟨Shards.hash p / 64, 1 <<< (Shards.hash p % 64), Shards.shard p,
   ShardFrames.marked x p, Shards.has x p⟩

def filter (r : Reply) (p : Nat) : List Event :=
  [.bit p, .load r.word, .test r.word r.mask]

def locked (r : Reply) (p : Nat) (e : Event) : List Event :=
  [.shard p, .lock r.shard, e, .unlock r.shard]

def contains (r : Reply) (p : Nat) : Request State :=
  let log := filter r p ++ if r.bit then locked r p (.probe r.shard p) else []
  ⟨body_contains, OwnershipMir.contains, device r, ⟨p, [], [], True⟩, [Slots.bit (!r.bit)],
   fun s => s.locals 0 = .number (Slots.bit (if r.bit then r.member else false)) ∧
     s.events.reverse = log ∧ s.due⟩

def forget (r : Reply) (p : Nat) : Request State :=
  ⟨body_forget, OwnershipMir.forget, device r, ⟨p, [], [], True⟩, [],
   fun s => s.locals 0 = .number (Slots.bit r.member) ∧
     s.events.reverse = locked r p (.remove r.shard p)⟩

def record (r : Reply) (p : Nat) : Request State :=
  let mark := if r.bit then [] else [Event.mark r.word r.mask]
  let log := filter r p ++ mark ++ locked r p (.insert r.shard p)
  ⟨body_record, OwnershipMir.record, device r, ⟨p, [], [], True⟩, [Slots.bit (!r.bit), 1],
   fun s => s.events.reverse = log ∧ s.due⟩

def Law := ∀ x p, let r := reply x p
  Valid (contains r p) ∧ Valid (forget r p) ∧
    (Shards.has x p = false → Valid (record r p))

end MVCC.ShardDevice
