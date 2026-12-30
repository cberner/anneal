-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrantSize
import DeviceCall
import MirEvidenceBuddyMir
import BuddyMir

namespace MVCC.CeilRun
open MirView ControllerPath DeviceCall GrantSize

-- A number carries the answers for the unsigned integer primitives.
-- Only numbers with one set bit admit a trailing-zero count here.
-- Keep that operand as well as the converted u8 result.
inductive Cell where
  | plain
  | number (n : Nat) (single : Bool) (exponent : Nat)
  | scalar (n : Nat)
  | converted (n : Nat)

structure State where
  locals : Nat → Cell
  zeros : Option Nat

def put (s : State) (i : Nat) (v : Cell) : State :=
  { s with locals := fun j => bif j == i then v else s.locals j }

def operand (s : State) : Input → Cell
  | .move ⟨i, []⟩ | .copy ⟨i, []⟩ => s.locals i
  | _ => .plain

def scalar (s : State) (a : Input) : Option Nat :=
  match operand s a with
  | .scalar k => some k
  | _ => none

def primitive (s : State) (i : Nat) : String → Cell → Option State
  | "core::num::<impl usize>::is_power_of_two", .number _ b _ =>
    some (put s i (.scalar (Slots.bit b)))
  | "core::num::<impl usize>::next_power_of_two", .number _ false k =>
    some (put s i (.number (2 ^ k) true k))
  | "core::num::<impl usize>::trailing_zeros", .number n true k =>
    some (put { s with zeros := some n } i (.scalar k))
  | "core::convert::TryInto::try_into", .scalar k => some (put s i (.converted k))
  | "core::result::Result::<T, E>::unwrap", .converted k => some (put s i (.scalar k))
  | _, _ => none

def step (_ : Nat) (op : Instruction) (s : State) : Option State :=
  match op with
  | .statement (.assign ⟨i, []⟩ (.use a _)) => some (put s i (operand s a))
  | .statement (.live i) | .statement (.dead i) => some (put s i .plain)
  | .edge (.call f [a] i _) => primitive s i f.path (operand s a)
  | .edge (.switch ..) | .edge (.jump _) | .edge .done => some s
  | _ => none

def device : MirEval.Device State := ⟨scalar, step⟩

def query (n : Nat) (single : Bool) (k : Nat) : Request State :=
  ⟨MirEvidenceBuddyMir.body_ceil, BuddyMir.ceil, device,
    put ⟨fun _ => .plain, none⟩ 1 (.number n single k),
    [Slots.bit single], fun s =>
      s.locals 0 = .scalar k ∧ s.zeros = some (if single then n else 2 ^ k)⟩

def request (n : Nat) := query n (exactPower n) (ceil n)

def Law :=
  ∀ n, ceil n ≤ 20 → Valid (request n) ∧
    ∀ M (i : Invocation M State), Started (request n) i →
      let s := i.view.read i.input.after
      s.locals 0 = .scalar (ceil n) ∧ s.zeros = some (power n) ∧
        power n < 18446744073709551616 ∧ ceil n < 256

end MVCC.CeilRun
