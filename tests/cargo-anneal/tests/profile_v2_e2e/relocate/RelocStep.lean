-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocPages
import RelocInput

namespace Reloc
open Spec

-- This is a projection of values on successful paths. Moves and shared
-- borrows read the value. A mutable borrow of a local keeps its slot for
-- writeback, and the page buffer is shared by its slice and mutator.
-- No claim here covers retags, provenance, aliasing or destructor safety.
inductive Data where
  | num (n : Nat)
  | test (p : Prop)
  | fields (xs : List Data)
  | tagged (v : Nat) (xs : List Data)
  | alias (slot : Nat) (x : Data)
  | page (p : Page)
  | input (p : Page) (bs : Bytes)
  | bytes (bs : Bytes)
  | owner
  | output
  | span (lo hi : Nat)
  | allocator
  | memoryArc
  | setArc
  | transaction
  | allocated
  | guard
  | queue
  | scratch
  | tracker
  | phantom
  | map
  | mutex
  | lockGuard
  | vector
  | ignoreTracker

def unitVal := Data.fields []
def absent := Data.tagged 0 []
def present (x : Data) := Data.tagged 1 [x]
def ok (x : Data) := Data.tagged 0 [x]
def flag (b : Bool) := Data.num (if b then 1 else 0)
def range (i n : Nat) := Data.fields [.num i, .num n]

def value : Data → Data
  | .alias _ v => v
  | x => x

abbrev Regs := Nat → Option Data

def set (s : Regs) (i : Nat) (v : Option Data) : Regs :=
  fun j => if i = j then v else s j

def init (xs : List Data) : Regs
  | 0 => none
  | i + 1 => (xs.map value)[i]?

def keep (s : Regs) : List Nat → Regs
  | [] => fun _ => none
  | i :: is => set (keep s is) i (s i)

def writeBack (s : Regs) (xs : List Data) (x : Data) :=
  match xs with
  | .alias slot _ :: _ => set s slot (some x)
  | _ => s

def project (s : Regs) (buf : Bytes) (x : Data) (part : Part) : Option Data :=
  match part, x with
  | .deref, v => some (value v)
  | .field 0, .allocator => some .memoryArc
  | .field 2, .allocator => some .setArc
  | .field i, .fields xs => xs[i]?
  | .variant i, .tagged j xs => if i = j then some (.fields xs) else none
  | .index i, v =>
    match s i with
    | some (.num n) =>
      match v with
      | .output => buf[n]?.map (fun b => .num b.toNat)
      | .bytes bs => bs[n]?.map (fun b => .num b.toNat)
      | _ => none
    | _ => none
  | _, _ => none

def projectAll (s : Regs) (buf : Bytes) : List Part → Option Data → Option Data
  | [], v => v
  | _ :: _, none => none
  | p :: ps, some x => projectAll s buf ps (project s buf x p)

def load (s : Regs) (buf : Bytes) (p : Place) :=
  projectAll s buf p.parts (s p.slot)

def operand (s : Regs) (buf : Bytes) : Operand → Option Data
  | .copy p | .move p => load s buf p
  | .bits n | .byteRef n => some (.num n)
  | .unit => some unitVal

def args (s : Regs) (buf : Bytes) : List Operand → Option (List Data)
  | [] => some []
  | x :: xs =>
    match operand s buf x, args s buf xs with
    | some a, some as => some (a :: as)
    | _, _ => none

-- Only the non-overflowing projections are used. Each addition or
-- multiplication in the slot arithmetic is followed by its MIR assert.
def checked (n : Nat) := Data.fields [.num n, .test (2^64 ≤ n)]

def binary (op : Bin) (x y : Nat) : Data :=
  match op with
  | .add => checked (x + y)
  | .mul => checked (x * y)
  | .eq => .test (x = y)
  | .lt => .test (x < y)
  | .le => .test (x ≤ y)
  | .ge => .test (y ≤ x)

def mutableRef (s : Regs) (p : Place) : Option Data :=
  match p.parts with
  | [] => (s p.slot).map (.alias p.slot)
  | [.deref] =>
    match s p.slot with
    | some (.fields xs) => some (.alias p.slot (.fields xs))
    | v => v
  | _ => none

def eval (s : Regs) (buf : Bytes) : Expr → Option Data
  | .use x _ | .widen x | .unsize x => operand s buf x
  | .borrow p false | .metadataPtr p => load s buf p
  | .borrow p true => mutableRef s p
  | .len x =>
    match operand s buf x with
    | some (.bytes bs) => some (.num bs.length)
    | some .output => some (.num buf.length)
    | _ => none
  | .variant p =>
    match load s buf p with
    | some (.tagged v _) => some (.num v)
    | _ => none
  | .binary op x y =>
    match operand s buf x, operand s buf y with
    | some (.num a), some (.num b) => some (binary op a b)
    | _, _ => none
  | .fields (.tagged v) xs => (args s buf xs).map (.tagged v)
  | .fields _ xs => (args s buf xs).map .fields

def assign (s : Regs) (p : Place) (x : Data) : Option Regs :=
  match p.parts with
  | [] => some (set s p.slot (some x))
  | [.deref, .field i] =>
    match s p.slot with
    | some (.fields xs) =>
      if i < xs.length then some (set s p.slot (some (.fields (xs.set i x))))
      else none
    | _ => none
  | _ => none

def statements (buf : Bytes) : List Stmt → Regs → Option Regs
  | [], s => some s
  | .bind p x :: rest, s =>
    match (eval s buf x).bind (assign s p) with
    | some t => statements buf rest t
    | none => none
  | .live i :: rest, s | .dead i :: rest, s => statements buf rest (set s i none)
  | .mention _ :: rest, s => statements buf rest s

inductive Action where
  | jump (pc : Nat)
  | choice (p : Prop) (yes no : Nat)
  | check (p : Prop) (pc : Nat)
  | call (f : Site) (xs : List Data) (dst pc : Nat)
  | drop (x : Data) (pc : Nat)
  | done (ret first : Data)

def target (n fallback : Nat) : List (Nat × Nat) → Nat
  | [] => fallback
  | (k, pc) :: arms => if k = n then pc else target n fallback arms

def exit (arity : Nat) (s : Regs) (buf : Bytes) : Exit → Option Action
  | .jump pc => some (.jump pc)
  | .switch x arms fallback =>
    match operand s buf x with
    | some (.num n) => some (.jump (target n fallback arms))
    | some (.test p) =>
      some (.choice p (target 1 fallback arms) (target 0 fallback arms))
    | _ => none
  | .check x expected pc =>
    match operand s buf x with
    | some (.test p) => some (.check (if expected then p else ¬p) pc)
    | _ => none
  | .call f xs dst pc => (args s buf xs).map (fun vs => .call f vs dst pc)
  | .drop p pc => (load s buf p).map (fun v => .drop v pc)
  | .return_ =>
    match s 0, (if arity = 0 then some unitVal else s 1) with
    | some x, some y => some (.done x y)
    | _, _ => none
  | .unreachable_ | .halted => none

def step (b : Instance) (pc : Nat) (s : Regs) (buf : Bytes) :
    Option (Regs × Action) :=
  match b.blocks[pc]? with
  | none => none
  | some block =>
    match statements buf block.code s with
    | none => none
    | some t => (exit b.arity t buf block.exit).map (fun a => (t, a))

end Reloc
