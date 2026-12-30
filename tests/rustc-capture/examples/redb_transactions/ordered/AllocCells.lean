-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpanRun
import GrantFrames

namespace MVCC.AllocCells
open MirView ControllerPath Buddy

-- The address arguments in allocate_helper use the page size as
-- the data offset. Model the storage fields separately from the
-- lock on the allocator, the page tracker and the private set.
structure Geometry where
  size : Nat
  stride : Nat
  padding : Nat

def Geometry.layout (g : Geometry) : Layout :=
  ⟨g.size, g.stride, g.padding, g.size⟩

inductive Cell where
  | plain
  | allocator (g : Geometry) (low : Bool)
  | mutator (g : Geometry) (low : Bool)
  | deferred
  | memory (g : Geometry)
  | mutex
  | lock
  | tracker
  | region (index : Nat)
  | hints
  | privateSet
  | storage
  | policy (low : Bool)
  | number (n : Nat)
  | candidate (p : Option Nat)
  | page (p : Nat)
  | span (start finish : Nat)
  | difference (start finish : Nat)
  | guard (condition : Prop)
  | buffer (start len : Nat)
  | writable (p first len : Nat)
  | ok (v : Cell)
  | next (v : Cell)
  | failed (error : Nat)
  | stopped (error : Nat)
  | residual (error : Nat)

inductive Effect where
  | allocate (g : Geometry) (bytes : Nat) (low : Bool)
  | helper (g : Geometry) (bytes low : Nat)
  | conditional (p : Nat)
  | detach (p : Nat)
  | remove (p : Nat)
  | freeOwned (g : Geometry) (p : Nat)
  | enqueue (p : Nat)
  | contains (p : Nat)
  | access (g : Geometry) (p : Nat)
  | checkOrder (p : Nat)
  | track (p : Nat)
  | untrack (p : Nat)
  | free (region index order : Nat)
  | mark (region order : Nat)
  | invalidate (start len : Nat)
  | cancel (start len : Nat)
  | record (p : Nat)
  | round (units : Nat)
  | search (order low : Nat) (p : Option Nat)
  | grow (order : Nat)
  | address (p : Nat) (args : Layout)
  | write (start len fresh : Nat)
  | unlock

structure State where
  initial : Nat → Cell
  writes : ReplayDevice.Assignments Cell
  attempts : List (Option Nat)
  effects : List Effect
  due : Prop

def start (a b c : Cell) (attempts : List (Option Nat)) : State :=
  ⟨(fun | 1 => a | 2 => b | 3 => c | _ => .plain), [], attempts, [], True⟩

def State.locals (s : State) := ReplayDevice.resolve s.writes s.initial

def State.put (s : State) (i : Nat) (v : Cell) : State :=
  { s with writes := (i, v) :: s.writes }

def State.note (s : State) (e : Effect) : State :=
  { s with effects := e :: s.effects }

def load (s : State) (p : Place) : Cell :=
  match p.fields, s.locals p.base with
  | [], v | [.deref], v => v
  | [.deref, .field 1 _], .mutator g b => .allocator g b
  | [.deref, .field 2 _], .mutator _ _ => .deferred
  | [.deref, .field 3 _], .mutator _ _ => .tracker
  | [.deref, .field 1 _], .allocator _ b => .policy b
  | [.deref, .field 0 _], .allocator g _ => .memory g
  | [.deref, .field 2 _], .allocator _ _ => .privateSet
  | [.deref, .field 1 _], .memory _ => .storage
  | [.deref, .field 2 _], .memory _ => .mutex
  | [.deref, .field 9 _], .memory g => .number g.size
  | [.deref, .field 10 _], .memory g => .number g.stride
  | [.deref, .field 11 _], .memory g => .number g.padding
  | [.variant 0, .field 0 _], .ok v | [.variant 0, .field 0 _], .next v => v
  | [.variant 1, .field 0 _], .candidate (some a) => .page a
  | [.variant 1, .field 0 _], .stopped e => .residual e
  | [.field 0 _], .page p => .number (Pages.page p).region
  | [.field 1 _], .page p => .number (Pages.page p).index
  | [.field 2 _], .page p => .number (Pages.page p).order
  | [.field 0 _], .span a _ | [.field 1 _], .span _ a => .number a
  | [.field 0 _], .difference a b => .number (b - a)
  | [.field 1 _], .difference a b => .guard (a ≤ b)
  | _, _ => .plain

def read (s : State) : Input → Cell
  | .move p | .copy p => load s p
  | .scalar _ n => .number n
  | _ => .plain

def scalar (s : State) (a : Input) : Option Nat :=
  match read s a with
  | .guard _ => some 0
  | .number n => some n
  | _ => none

def tag : Cell → Cell
  | .policy b => .number (Slots.bit b)
  | .ok _ | .next _ | .candidate none => .number 0
  | .candidate (some _) | .stopped _ | .failed _ => .number 1
  | _ => .plain

def evaluate (s : State) : Expr → Cell
  | .use a _ => read s a
  | .borrow _ _ p => load s p
  | .tag p => tag (load s p)
  | .binary "SubWithOverflow" b a =>
    match read s a, read s b with
    | .number first, .number last => .difference first last
    | _, _ => .plain
  | .aggregate "core::prelude::v1::Ok" _ [a] => .ok (read s a)
  | .aggregate "tree_store::page_store::base::PageMut" _ [a, b, _] =>
    match read s a, read s b with
    | .buffer first len, .page q => .writable q first len
    | _, _ => .plain
  | _ => .plain

abbrev Service := State → Nat → String → List Cell → Option State

-- Project an opaque storage error to the same token at each call.
-- Both wrappers return directly when Try takes the residual branch.
def returning (normal : Service) (s : State) (i : Nat) : String → List Cell → Option State
  | "core::ops::Try::branch", [.failed e] => some (s.put i (.stopped e))
  | "core::ops::FromResidual::from_residual", [.residual e] => some (s.put i (.failed e))
  | name, args => normal s i name args

def step (service : Service) (_ : Nat) (op : Instruction) (s : State) : Option State :=
  match op with
  | .statement (.assign ⟨i, []⟩ e) => some (s.put i (evaluate s e))
  | .statement (.live i) | .statement (.dead i) => some (s.put i .plain)
  | .statement (.mention _) => some s
  | .edge (.call f args i _) => service s i f.path (args.map (read s))
  | .edge (.drop ⟨i, []⟩ _ false) =>
    match s.locals i with
    | .lock => some ((s.put i .plain).note .unlock)
    | _ => none
  | .edge (.check a false _ _ _) =>
    match read s a with
    | .guard test => some { s with due := s.due ∧ test }
    | _ => none
  | .edge (.jump _) | .edge (.switch ..) | .edge .done => some s
  | _ => none

def device (service : Service) : MirEval.Device State := ⟨scalar, step service⟩

def value (g : Geometry) (p : Nat) :=
  Cell.writable p (address g.layout (Pages.page p)) (Pages.capacity g.size p)

def Result (g : Geometry) (p : Nat) (expected : List Effect) (s : State) :=
  s.locals 0 = .ok (value g p) ∧ s.effects = expected ∧ s.attempts = [] ∧ s.due

end MVCC.AllocCells
