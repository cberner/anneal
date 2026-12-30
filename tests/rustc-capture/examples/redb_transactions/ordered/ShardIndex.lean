-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Shards
import DeviceCall

namespace MVCC.ShardIndex
open ControllerPath DeviceCall MirView Pages

-- Compute the word and the one-hot mask. Preserve the individual
-- page components until the ORs in filter_bit.
inductive Cell where
  | plain
  | page (p : Nat)
  | number (n : Nat)
  | pair (x y : Nat)
  | checked (value : Nat) (ok : Prop)
  | test (value : Nat) (ok : Prop)
  | converted (n : Nat)
  | shards
  | slot (n : Nat)
  | lock (n : Nat)

structure State where
  initial : Nat → Cell
  writes : ReplayDevice.Assignments Cell
  due : Prop

def State.locals (s : State) := ReplayDevice.resolve s.writes s.initial

def State.put (s : State) (i : Nat) (v : Cell) := { s with writes := (i, v) :: s.writes }

def load (s : State) (p : Place) :=
  match p.fields, s.locals p.base with
  | [], v | [.deref], v => v
  | [.field 0 _], .page n => .number (page n).region
  | [.field 1 _], .page n => .number (page n).index
  | [.field 2 _], .page n => .number (page n).order
  | [.field 0 _], .checked n _ => .number n
  | [.field 1 _], .checked _ ok => .test 0 ok
  | [.deref, .field 0 _], .shards => .shards
  | [.deref, .field 0 _], .slot n => .lock n
  | _, _ => Cell.plain

def read (s : State) : Input → Cell
  | .move p | .copy p => load s p
  | .scalar _ n => .number n
  | .constant _ "tree_store::page_store::page_manager::UNCOMMITTED_FILTER_BITS_LOG2" =>
    .number 14
  | .constant _ "core::num::<impl usize>::BITS"
  | .constant _ "tree_store::page_store::page_manager::UNCOMMITTED_SHARDS" => .number 64
  | _ => .plain

def scalar (s : State) (a : Input) : Option Nat :=
  match read s a with
  | .number n | .test n _ => some n
  | _ => none

def binary : String → Nat → Nat → Cell
  | "Lt", x, y => .test 1 (x < y)
  | "Eq", x, y => .test 0 (x ≠ y)
  | "SubWithOverflow", x, y => .checked (x - y) (y ≤ x)
  | "Shl", x, y => .number (x <<< y)
  | "Shr", x, y => .number (x >>> y)
  | "BitOr", x, y => .number (x ||| y)
  | "Rem", x, y => .number (x % y)
  | "Div", x, y => .number (x / y)
  | _, _, _ => .plain

def eval (s : State) : Expr → Cell
  | .use a _ | .cast "IntToInt" a _ => read s a
  | .borrow _ _ p => load s p
  | .binary op a b =>
    match read s a, read s b with
    | .number x, .number y => binary op x y
    | _, _ => .plain
  | .aggregate "tuple" _ [a, b] =>
    match read s a, read s b with
    | .number x, .number y => .pair x y
    | _, _ => .plain
  | _ => .plain

def call (s : State) (i : Nat) : String → List Cell → Option State
  | "core::convert::From::from", [.number n] => some (s.put i (.number n))
  | "core::num::<impl u64>::wrapping_mul", [.number n, .number k] =>
    some (s.put i (.number ((n * k) % 18446744073709551616)))
  | "core::convert::TryFrom::try_from", [.number n] =>
    some (s.put i (.converted n))
  | "core::result::Result::<T, E>::unwrap", [.converted n] =>
    some { s.put i (.number n) with due := s.due ∧ n < 18446744073709551616 }
  | "core::ops::Index::index", [.shards, .number n] =>
    some { s.put i (.slot n) with due := s.due ∧ n < 64 }
  | _, _ => none

def step (_ : Nat) (op : Instruction) (s : State) : Option State :=
  match op with
  | .statement (.assign ⟨i, []⟩ x) => some (s.put i (eval s x))
  | .statement (.live i) | .statement (.dead i) => some (s.put i .plain)
  | .edge (.call f args i _) => call s i f.path (args.map (read s))
  | .edge (.check a _ _ _ _) =>
    match read s a with
    | .test _ ok => some { s with due := s.due ∧ ok }
    | _ => none
  | .edge .done => some s
  | _ => none

def device : MirEval.Device State := ⟨scalar, step⟩

def index (p : Nat) : Request State :=
  ⟨MirEvidenceOwnershipMir.body_shard, OwnershipMir.shard, device,
   ⟨(fun | 1 => .shards | 2 => .page p | _ => .plain), [], True⟩, [],
    fun s => s.locals 0 = .lock (Shards.shard p) ∧ s.due⟩

def filter (p : Nat) : Request State :=
  ⟨MirEvidenceOwnershipMir.body_flag, OwnershipMir.flag, device,
   ⟨(fun | 1 => .page p | _ => .plain), [], True⟩, [],
    fun s => s.locals 0 = .pair (Shards.hash p / 64) (1 <<< (Shards.hash p % 64)) ∧ s.due⟩

def Law :=
  ∀ p, Valid (index p) ∧ Valid (filter p) ∧ Shards.shard p < 64 ∧ Shards.hash p / 64 < 256

end MVCC.ShardIndex
