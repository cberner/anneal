-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeCheckSpec
import EntryCodeSpec

namespace Direct
open Dispatch Spec TreeFlow

-- Only this value projection uses the Step registers. Alias 1000 is
-- the root cell, separate from every local in each entry body.
-- Copies and moves read the same value. Drop elaboration retains a
-- discriminant after the payload moves, so reading the original tag
-- must still work. No lifetime property follows from this projection.
def project (s : Regs) (x : Data) : List Selector → Option Data
  | [] => some x
  | .deref :: more => do project s (← read s x) more
  | .field i :: more => do
    let .fields xs := x | none
    project s (← xs[i]?) more
  | .variant i :: more => do
    let .tagged j xs := x | none
    if i = j then project s (.fields xs) more else none

def load (s : Regs) (p : Address) : Option Data := do
  project s (← s p.base) p.path

def argument (s : Regs) : Arg → Option Data
  | .unit => some unit
  | .bits n => some (.word n)
  | .move p | .copy p => load s p

def args (s : Regs) : List Arg → Option (List Data)
  | [] => some []
  | x :: xs => do some ((← argument s x) :: (← args s xs))

def evaluate (s : Regs) : Expression → Option Data
  | .use x _ => argument s x
  | .borrow p _ => load s p
  | .variant p => do
    let .tagged i _ ← load s p | none
    some (.word i)
  | .fields none xs => do some (.fields (← args s xs))
  | .fields (some i) xs => do some (.tagged i (← args s xs))
  | .add a b => do
    arithmetic .addWithOverflow (← argument s a) (← argument s b)
  | .sub a b => do
    arithmetic .subWithOverflow (← argument s a) (← argument s b)

-- Compare register numbers directly. A chain of updates can
-- otherwise exhaust elaboration depth on the last root access.
def set (s : Regs) (i : Nat) (v : Option Data) : Regs :=
  fun j => match Nat.beq j i with
    | true => v
    | false => s j

def store (s : Regs) (p : Address) (x : Data) : Option Regs :=
  match p.path with
  | [] => some (set s p.base (some x))
  | [.deref] => do
    let .alias i ← s p.base | none
    let _ ← s i
    some (set s i (some x))
  | _ => none

def instructions (s : Regs) : List Statement → Option Regs
  | [] => some s
  | .bind dst src :: tail => do
    instructions (← store s dst (← evaluate s src)) tail
  | .live i :: tail | .dead i :: tail => instructions (set s i none) tail
  | .nop :: tail | .mention _ :: tail => instructions s tail

inductive Transfer where
  | jump (next : Nat)
  | check (test : Prop) (next : Nat)
  | drop (v : Data) (next : Nat)
  | call (id : Nat) (inputs : List Data) (dst next : Nat)
  | finish (inputs : List Data) (dst next : Nat)
  | done (out root : Data)

def returned (s : Regs) (dst next : Nat) (v : Data) :=
  some (set s dst (some v), Transfer.jump next)

-- Distinguish core operations, the page-store callbacks and the
-- unique callback which can write the root cell. An error residual,
-- an unrecognized argument or a wrong variant has no success step.
def site : Target → Option Nat
  | .getPage => some Site.getPage
  | .descendInsert => some Site.descendInsert
  | .descendDelete => some Site.descendDelete
  | .newBranch => some Site.newBranch
  | .pushChild => some Site.pushChild
  | .pushKey => some Site.pushBorrowed
  | .buildBranch => some Site.buildBranch
  | .newRoot => some Site.newRoot
  | .newLeaf => some Site.newLeaf
  | .pushPair => some Site.pushPair
  | .buildLeaf => some Site.buildLeaf
  | .writtenMemory => some Site.writtenMemory
  | .newLeafView => some Site.newLeafView
  | .firstValue => some Site.firstValue
  | .number => some Site.builtNumber
  | .writableGuard => some Site.writableGuard
  | .width => some Site.keyWidth
  | _ => none

def call (s : Regs) (dst next : Nat) (f : Target)
    (xs : List Data) : Option (Regs × Transfer) :=
  match f, xs with
  | .branch, [.tagged 0 [v]] => returned s dst next (.tagged 0 [v])
  | .isSome, [.tagged 1 [_]] | .isNone, [.tagged 0 []] =>
    returned s dst next (.word 1)
  | .isSome, [.tagged 0 []] | .isNone, [.tagged 1 [_]] =>
    returned s dst next (.word 0)
  | .tracking, [.token 6] => returned s dst next tracking
  | .len, [.bytes bs] => returned s dst next (.word bs.length)
  | .finish, _ => some (s, .finish xs dst next)
  | _, _ => do some (s, .call (← site f) xs dst next)

def choose (n fallback : Nat) : List (Nat × Nat) → Nat
  | [] => fallback
  | (i, j) :: rest => if i = n then j else choose n fallback rest

def exit (s : Regs) : End → Option (Regs × Transfer)
  | .dead => none
  | .jump next => some (s, .jump next)
  | .switch x arms other => do
    let .word n ← argument s x | none
    some (s, .jump (choose n other arms))
  | .check x expected next => do
    let .test p ← argument s x | none
    some (s, .check (if expected then p else ¬p) next)
  | .drop p next => do some (s, .drop (← load s p) next)
  | .call f xs dst next => do
    call s dst next f (← args s xs)
  | .return_ => do some (s, .done (← s 0) (← s 1000))

def step (b : List Block) (i : Nat) (s : Regs) : Option (Regs × Transfer) := do
  let block ← b[i]?
  exit (← instructions s block.code) block.exit

end Direct
