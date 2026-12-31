-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutMir
import ScanCallSpec

namespace MutCursor
open Scan (Data Address Place Regs unit read address assign put load)

-- Use the scan projection's values, places and caller cells. Tags above
-- the enum discriminants carry the identity of a resolved FnOnce body.
-- The fields of the value remain the closure's captures in MIR order.
def closure : Method → List Data → Option Data
  | .lowerBody, xs => some (.tag 100 xs)
  | .upperBody, xs => some (.tag 101 xs)
  | .reseek, xs => some (.tag 102 xs)
  | .applyBody, xs => some (.tag 103 xs)
  | .endBody, xs => some (.tag 104 xs)
  | .beforeBody, xs => some (.tag 105 xs)
  | .afterBody, xs => some (.tag 106 xs)
  | .inspectRight, xs => some (.tag 107 xs)
  | .inspectLeft, xs => some (.tag 108 xs)
  | .moveRight, xs => some (.tag 109 xs)
  | .moveLeft, xs => some (.tag 110 xs)
  | .deleteRight, xs => some (.tag 111 xs)
  | .deleteLeft, xs => some (.tag 112 xs)
  | .boundBytes, xs => some (.tag 113 xs)
  | .guards, xs => some (.tag 114 xs)
  | .remember, xs => some (.tag 115 xs)
  | .addKey, xs => some (.tag 116 xs)
  | .copyKey, xs => some (.tag 117 xs)
  | .copyFirst, xs => some (.tag 118 xs)
  | .fetch, xs => some (.tag 119 xs)
  | _, _ => none

def operand (s : Regs) : Arg → Option Data
  | .copy p | .move p => read s p
  | .bits n => some (.bits n)
  | .unit => some unit
  | .text => some (.shared .text)
  | .parts => some .someFn
  | .direction n => some (.shared (.tag n []))

def operands (s : Regs) : List Arg → Option (List Data)
  | [] => some []
  | x :: xs => do some ((← operand s x) :: (← operands s xs))

def box (run : Data) := Data.fields [.fields [run]]

-- The driver checks these non-retagging dereference copies have type
-- Box<InsertRun>. Preserve the address of the pointee for later writes
-- through the Unique and NonNull fields. An owned or shared read needs
-- only the value. This projection assumes valid pointers and loans.
def boxCopy (s : Regs) (slot : Nat) : Option Data := do
  match ← s slot with
  | .alias a =>
    let .fields [.fields [_]] ← load s a | none
    some (box (.alias ⟨a.slot, a.fields ++ [0, 0]⟩))
  | .shared v => some v
  | _ => none

def expression (s : Regs) : Expr → Option Data
  | .use (.copy ⟨i, [.deref]⟩) false => boxCopy s i
  | .use arg _ => operand s arg
  | .borrow p false => do some (.shared (← read s p))
  | .borrow p true => do some (.alias (← address s p))
  | .discr p => do
    let .tag n _ ← read s p | none
    some (.bits n)
  | .boxPtr p => do
    match ← read s p with
    | .alias a => some (.alias a)
    | v => some (.shared v)
  | .binary op a b => do
    let .bits i ← operand s a | none
    let .bits j ← operand s b | none
    some (Scan.binary op i j)
  | .aggregate none args => do some (.fields (← operands s args))
  | .aggregate (some n) args => do some (.tag n (← operands s args))
  | .closure m args => do closure m (← operands s args)

-- Batch a block's temporary writes. Reading an early argument then
-- needs only one fallback per block. The first match wins, including
-- when a lifetime marker has cleared a previously initialized slot.
abbrev Updates := List (Nat × Option Data)

def recent (i : Nat) : Updates → Option (Option Data)
  | [] => none
  | (j, v) :: tail => cond (Nat.beq i j) (some v) (recent i tail)

def overlay (s : Regs) (xs : Updates) : Regs :=
  fun i => (recent i xs).getD (s i)

def statements (s : Regs) (xs : Updates) : List Statement → Option Regs
  | [] => some (overlay s xs)
  | .assign ⟨i, []⟩ e :: tail => do
    let v ← expression (overlay s xs) e
    statements s ((i, some v) :: xs) tail
  | .assign p e :: tail => do
    let t := overlay s xs
    -- A store through a place can change any earlier slot.
    statements (← assign t p (← expression t e)) [] tail
  | .live i :: tail | .dead i :: tail => statements s ((i, none) :: xs) tail
  | .mention _ :: tail => statements s xs tail

-- The removal mapper captures a mutable loan of pending_reseek. Pass
-- that loan as a formal to give it backing storage like any other &mut,
-- then reconstruct the environment in the callee's frame.
def start (m : Method) (args : List Data) : Regs :=
  let (vs, s) := Scan.bindArgs 1 args
  let inputs := match m, vs with
    | .remember, [ref, v] => [Data.tag 115 [ref], v]
    | _, _ => vs
  if inputs.length = Mir.arity m then
    put (Scan.populate s 1 inputs) 1000 unit
  else Scan.blank

end MutCursor
