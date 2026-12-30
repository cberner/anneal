-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeviceCall
import Buddy
import MirEvidenceOwnershipMir

namespace MVCC.SpanRun
open MirView ControllerPath DeviceCall Buddy Pages

def word := 18446744073709551616
def width (size p : Nat) := 2 ^ (page p).order * size

-- Interpret unsigned arithmetic over Nat. Every checked operation
-- leaves a side condition, including the shift. A successful result
-- requires their conjunction for the operands actually consumed.
inductive Cell where
  | plain
  | number (n : Nat)
  | receiver (p : Nat)
  | checked (value : Nat)
  | guard (answer : Nat) (condition : Prop)
  | span (first last : Nat)

structure State where
  initial : Nat → Cell
  writes : ReplayDevice.Assignments Cell
  widths : List (Nat × Nat)
  due : Prop

def State.locals (s : State) := ReplayDevice.resolve s.writes s.initial

def State.put (s : State) (i : Nat) (v : Cell) : State :=
  { s with writes := (i, v) :: s.writes }

def load (s : State) (p : Place) : Cell :=
  match p.fields, s.locals p.base with
  | [], v | [.deref], v => v
  | [.deref, .field 0 _], .receiver a => .number (page a).region
  | [.deref, .field 1 _], .receiver a => .number (page a).index
  | [.deref, .field 2 _], .receiver a => .number (page a).order
  | [.field 0 _], .checked n => .number n
  | [.field 1 _], .checked n => .guard 0 (n < word)
  | _, _ => .plain

def read (s : State) : Input → Cell
  | .move p | .copy p => load s p
  | .scalar _ n => .number n
  | _ => .plain

def scalar (s : State) (a : Input) : Option Nat :=
  match read s a with
  | .guard n _ | .number n => some n
  | _ => none

def binary : String → Nat → Nat → Cell
  | "Lt", x, y => .guard 1 (x < y)
  | "Shl", 1, y => .number (2 ^ y)
  | "MulWithOverflow", x, y => .checked (x * y)
  | "AddWithOverflow", x, y => .checked (x + y)
  | _, _, _ => .plain

def evaluate (s : State) : Expr → Cell
  | .use a _ => read s a
  | .borrow _ _ p => load s p
  | .binary op a b =>
    match read s a, read s b with
    | .number x, .number y => binary op x y
    | _, _ => .plain
  | .aggregate "core::ops::Range" _ [a, b] =>
    match read s a, read s b with
    | .number x, .number y => .span x y
    | _, _ => .plain
  | _ => .plain

def call (s : State) (i : Nat) : String → List Cell → Option State
  | "core::convert::From::from", [.number n] => some (s.put i (.number n))
  | "tree_store::page_store::base::PageNumber::page_size_bytes",
      [.receiver p, .number n] =>
    some { s.put i (.number (width n p)) with widths := (p, n) :: s.widths }
  | _, _ => none

def step (_ : Nat) (op : Instruction) (s : State) : Option State :=
  match op with
  | .statement (.assign ⟨i, []⟩ e) => some (s.put i (evaluate s e))
  | .statement (.live i) | .statement (.dead i) => some (s.put i .plain)
  | .edge (.call f args i _) => call s i f.path (args.map (read s))
  | .edge (.check a _ _ _ _) =>
    match read s a with
    | .guard _ condition => some { s with due := s.due ∧ condition }
    | _ => none
  | .edge (.jump _) | .edge (.switch ..) | .edge .done => some s
  | _ => none

def device : MirEval.Device State := ⟨scalar, step⟩

def sizeRequest (size p : Nat) : Request State :=
  ⟨MirEvidenceOwnershipMir.body_pageSize, OwnershipMir.pageSize, device,
   ⟨(fun | 1 => .receiver p | 2 => .number size | _ => .plain), [], [], True⟩, [],
   fun s => s.locals 0 = .number (width size p) ∧ s.widths = [] ∧ s.due⟩

def request (l : Layout) (p : Nat) : Request State :=
  ⟨MirEvidenceOwnershipMir.body_address, OwnershipMir.address, device,
   ⟨(fun | 1 => .receiver p | 2 => .number l.offset | 3 => .number l.stride
         | 4 => .number l.padding | 5 => .number l.size | _ => .plain), [], [], True⟩,
   [0], fun s => s.locals 0 = .span (address l (page p)) (stop l (page p)) ∧
     s.widths = [(p, l.size), (p, l.size)] ∧ s.due⟩

structure Checked (l : Layout) (p : Nat) : Prop where
  extent : Valid (sizeRequest l.size p)
  range : Valid (request l p)
  bytes : stop l (page p) - address l (page p) = capacity l.size p
  disjoint : Fits l (page p) → ∀ q, Fits l (page q) → Separate p q →
    Apart l (page p) (page q)

def Law :=
  ∀ l p, (page p).order ≤ 20 → stop l (page p) < word → Checked l p

end MVCC.SpanRun
