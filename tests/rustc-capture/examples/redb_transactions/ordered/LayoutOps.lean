-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LayoutMath
import TrimMir
import MirEvidenceTrimMir

namespace MVCC.LayoutOps
open FileGrowth MirView ControllerPath LayoutMath

structure Region where
  pages : Nat
  header : Nat
  size : Nat

def part (f : Format) (n : Nat) : Region := ⟨n, f.header, f.size⟩
def full (f : Format) := part f f.capacity

-- Distinguish an absent trailing layout from a region of size
-- zero. Keep all three fields until the caller checks the result.
structure Built where
  template : Region
  count : Nat
  tail : Option Region

def build (f : Format) (x : Layout) : Built :=
  ⟨full f, x.full, if x.tail = 0 then none else some (part f x.tail)⟩

inductive Cell where
  | plain
  | number (n : Nat)
  | narrow (n : Nat)
  | arithmetic (n : Nat) (safe : Prop)
  | flag (n : Nat) (holds : Prop)
  | memory (f : Format)
  | header (f : Format)
  | layout (f : Format) (x : Layout)
  | row (r : Region)
  | built (b : Built)
  | optional (r : Option Region)
  | tail (r : Region)
  | usable
  | mapped (n : Nat)
  | pair (a b : Nat)

inductive Event where
  | create (template : Region)
  | round (n size : Nat)
  | calculate (bytes : Nat) (f : Format)
  | count (f : Format) (x : Layout)
  | base (f : Format) (x : Layout) (i : Nat)
  | select (f : Format) (x : Layout) (i : Nat)
  | length (r : Region)

structure State where
  initial : Nat → Cell
  writes : ReplayDevice.Assignments Cell
  calls : List Event
  due : Prop

def start (a : Cell) (b c d : Cell := .plain) : State :=
  ⟨(fun | 1 => a | 2 => b | 3 => c | 4 => d | _ => .plain), [], [], True⟩

def State.get (s : State) := ReplayDevice.resolve s.writes s.initial

def State.put (s : State) (i : Nat) (v : Cell) : State :=
  let ⟨initial, writes, calls, due⟩ := s
  ⟨initial, (i, v) :: writes, calls, due⟩

def State.check (s : State) (p : Prop) := { s with due := s.due ∧ p }
def State.note (s : State) (e : Event) := { s with calls := e :: s.calls }

def load (s : State) (p : Place) : Cell :=
  match p.fields, s.get p.base with
  | [], v | [.deref], v => v
  | [.deref, .field 9 _], .memory f
  | [.deref, .field 4 _], .header f => .number f.size
  | [.deref, .field 0 _], .layout f _ => .row (full f)
  | [.deref, .field 1 _], .layout _ x => .number x.full
  | [.deref, .field 2 _], .layout f x => .tail (part f x.tail)
  | [.deref, .field 0 _], .row r => .number r.pages
  | [.deref, .field 1 _], .row r | [.field 1 _], .row r => .number r.header
  | [.deref, .field 2 _], .row r => .number r.size
  | [.field 0 _], .arithmetic a _ | [.field 0 _], .pair a _ => .number a
  | [.field 1 _], .arithmetic _ ok => .flag 0 ok
  | [.field 1 _], .pair _ b => .number b
  | [.variant 1, .field 0 _], .optional (some r) => .row r
  | _, _ => .plain

def read (s : State) : MirView.Input → Cell
  | .move p | .copy p => load s p
  | .scalar _ n => .number n
  | .constant _ "tree_store::page_store::layout::RegionLayout::usable_bytes" => .usable
  | _ => .plain

def scalar (s : State) (a : MirView.Input) : Option Nat :=
  match read s a with
  | .flag n _ | .number n => some n
  | _ => none

-- Choose a symbolic case for an open calculation. Each selected
-- branch or successful cast adds a condition on the operands.
-- count32 distinguishes the u32 increment from file offsets.
inductive Mode where
  | small | exactFit | partialFit | fullLast | partialLast
  | count32 (tail : Bool)

def wide : Mode → Nat
  | .count32 _ => 4294967296
  | _ => GrowMath.word

def binary (m : Mode) (pc : Nat) : String → Nat → Nat → Cell
  | "Lt", a, b =>
    match m with
    | .exactFit | .partialFit => .flag 0 (b ≤ a)
    | _ => .flag 1 (a < b)
  | "Gt", a, b =>
    match m, pc with
    | .exactFit, 11 => .flag 0 (a ≤ b)
    | _, _ => .flag 1 (b < a)
  | "Le", a, b => .flag 1 (a ≤ b)
  | "Eq", a, b =>
    match m, pc with
    | .partialFit, 17 | .partialLast, 2 => .flag 1 (a = b)
    | _, _ => .flag 0 (a ≠ b)
  | "Div", a, b => .number (a / b)
  | "MulWithOverflow", a, b => .arithmetic (a * b) (a * b < wide m)
  | "AddWithOverflow", a, b => .arithmetic (a + b) (a + b < wide m)
  | "SubWithOverflow", a, b => .arithmetic (a - b) (b ≤ a)
  | _, _, _ => .plain

def aggregate : String → List Cell → Cell
  | "core::prelude::v1::Some", [.row r] => .optional (some r)
  | "core::prelude::v1::None", [] => .optional none
  | "tuple", [.number a, .number b] => .pair a b
  | "tree_store::page_store::layout::RegionLayout", [.number n, .number h, .number s] =>
    .row ⟨n, h, s⟩
  | "tree_store::page_store::layout::DatabaseLayout", [.row r, .number n, .optional tail] =>
    .built ⟨r, n, tail⟩
  | _, _ => .plain

def evaluate (m : Mode) (pc : Nat) (s : State) : Expr → Cell
  | .use a _ => read s a
  | .borrow _ _ p => load s p
  | .tag p =>
    match load s p with
    | .optional none => .number 0
    | .optional (some _) => .number 1
    | _ => .plain
  | .binary op a b =>
    match read s a, read s b with
    | .number x, .number y => binary m pc op x y
    | _, _ => .plain
  | .aggregate op _ args => aggregate op (args.map (read s))
  | _ => .plain

end MVCC.LayoutOps
