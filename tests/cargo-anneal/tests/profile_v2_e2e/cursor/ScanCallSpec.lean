-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanDataSpec
import ScanMir

namespace Scan
open Spec

-- The driver reserves locals 1000 and up as backing storage for mutable
-- formals. Only the changes to those cells are returned to the caller.
def actuals (s : Regs) : List Data → Option (List Data × List Address)
  | [] => some ([], [])
  | x :: xs => do
    let (args, addrs) ← actuals s xs
    match x with
    | .alias a => some (.mutable (← load s a) :: args, a :: addrs)
    | _ => some (x :: args, addrs)

def bindArgs (i : Nat) : List Data → List Data × Regs
  | [] => ([], blank)
  | v :: vs =>
    let (tail, s) := bindArgs (i + 1) vs
    match v with
    | .mutable data => (.alias ⟨1000 + i, []⟩ :: tail, put s (1000 + i) data)
    | _ => (v :: tail, s)

def observe (i : Nat) : List Data → List Nat
  | [] => []
  | .mutable _ :: vs => (1000 + i) :: observe (i + 1) vs
  | _ :: vs => observe (i + 1) vs

def populate (s : Regs) (i : Nat) : List Data → Regs
  | [] => s
  | v :: vs => put (populate s (i + 1) vs) i v

-- For the FnMut seek closure the arguments are its captures. Reassemble
-- the environment in field order and pass its address. Only the captures
-- are observable after the call. Cell 2000 holds the temporary closure.
def start (m : Method) (args : List Data) : Regs :=
  let (vs, s) := bindArgs 1 args
  let (inputs, base) := match m with
    | .seekBody =>
      if vs.length = 6 then
        ([Data.alias ⟨2000, []⟩], put s 2000 (.closure .seekBody vs))
      else ([], blank)
    | _ => (vs, s)
  if inputs.length = Mir.arity m then put (populate base 1 inputs) 1000 unit else blank

def outputs (s : Regs) : List Nat → Option (List Data)
  | [] => some []
  | i :: rest => do some ((← s i) :: (← outputs s rest))

def writeBack (s : Regs) : List Address → List Data → Option Regs
  | [], [] => some s
  | a :: rest, v :: vs => do writeBack (← save s a v) rest vs
  | _, _ => none

-- Mutable references returned by the three accessors point into the
-- first argument. Translate the field path into the caller's frame.
def rebase (a : Address) : Data → Option Data
  | .alias ⟨1001, path⟩ => some (.alias ⟨a.slot, a.fields ++ path⟩)
  | _ => none

def returned (m : Method) (addrs : List Address) (out : Data) : Option Data :=
  match m with
  | .slotMut | .cursorMut => do rebase (← addrs.head?) out
  | .activeMut => do
    match out with
    | .tag 0 [] => some absent
    | .tag 1 [v] => some (present (← rebase (← addrs.head?) v))
    | _ => none
  | .pickRoot => some (present out)
  | _ => some out

structure Call where
  method : Method
  args : List Data
  addrs : List Address
  dst : Nat
  pc : Nat

def resume (s : Regs) (f : Call) (out : Data) (changes : List Data) : Option Regs := do
  let t ← writeBack s f.addrs changes
  some (put t f.dst (← returned f.method f.addrs out))

-- All effects that cannot reduce on symbolic inputs stay explicit at a
-- block boundary. Run requires evidence before any successor may run.
inductive Exit where
  | jump (pc : Nat)
  | choice (p : Prop) (yes no : Nat)
  | select (p : Prop) (yes no : Data) (dst pc : Nat)
  | check (p : Prop) (pc : Nat)
  | invoke (f : Call)
  | fetch (p : Page) (dst pc : Nat)
  | memory (p : Page) (dst pc : Nat)
  | leaf (p : Page) (page : Bytes) (key value : Option Nat) (dst pc : Nat)
  | branch (p : Page) (key : Option Nat) (dst pc : Nat)
  | find (page : Bytes) (xs : List Entry) (k : Bytes) (dst pc : Nat)
  | route (p : Page) (page : Bytes) (ks : List Bytes) (k : Bytes) (dst pc : Nat)
  | child (page : Bytes) (ps : List Page) (n i dst pc : Nat)
  | compare (a b dst pc : Nat)
  | rev (slot n dst pc : Nat)
  | index (xs : List Frame) (i dst pc : Nat)
  | indexMut (a : Address) (xs : List Frame) (i dst pc : Nat)
  | truncate (a : Address) (xs : List Frame) (n dst pc : Nat)
  | done (v : Data)

abbrev Transition := Option (Regs × Exit)

def result (s : Regs) (dst pc : Nat) (v : Data) : Transition :=
  some (put s dst v, .jump pc)

def invoke (s : Regs) (dst pc : Nat) (m : Method) (args : List Data) : Transition := do
  let (vs, addrs) ← actuals s args
  some (s, .invoke ⟨m, vs, addrs, dst, pc⟩)

-- FnMut::call_mut passes the logical arguments as one tuple. The resolved
-- fetch closures take a shared receiver. Option::map and is_none_or invoke
-- their closures by value on the Some payload.
def call (s : Regs) (dst pc : Nat) : Method → List Data → Transition
  | .seekBody, [.alias a, .fields []] => do
    let .closure .seekBody xs ← load s a | none
    invoke s dst pc .seekBody xs
  | .fetch, [.alias a, .fields [p]] => do
    let .closure .fetch xs ← load s a | none
    invoke s dst pc .fetch [.shared (.closure .fetch xs), p]
  | .seekBody, _ | .fetch, _ | .pickRoot, _ | .inLeaf, _ => none
  | m, args => invoke s dst pc m args

end Scan
