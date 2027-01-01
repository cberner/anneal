-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanCodeSpec
import ScanPathSpec

namespace Scan
open Spec Trusted.MirSemantics

-- Value projection for one stack frame. A shared reference snapshots a
-- value. A mutable reference retains the address of the local (or formal
-- backing cell) and the exact field path. Rust's reference validity and
-- exclusivity, correct moves, and noninterfering drops are premises of the
-- projection. It makes no claim about provenance or aliasing.
structure Address where
  slot : Nat
  fields : List Nat

inductive Data where
  | bits (n : Nat)
  | test (p : Prop)
  | fields (xs : List Data)
  | tag (index : Nat) (xs : List Data)
  | closure (method : Method) (xs : List Data)
  | shared (v : Data)
  | alias (a : Address)
  | element (a : Address) (i : Nat)
  | mutable (v : Data)
  | vector (xs : Bytes)
  | bytes (xs : Bytes)
  | frames (xs : List Frame)
  | rev (stop : Nat)
  | iter (xs : List Frame)
  | zip (xs ys : List Frame)
  | number (p : Page)
  | page (p : Page)
  | raw (p : Page) (page : Bytes) (kind : BitVec 8)
  | leaf (p : Page) (page : Bytes) (xs : List Entry)
  | branch (p : Page) (page : Bytes) (ps : List Page) (ks : List Bytes)
  | width (size : Option Nat)
  | ordering (o : OrderingVal)
  | failure (p : Page)
  | hidden (i : Nat)
  | resolver
  | hint
  | text
  | asSlice
  | someFn

def unit := Data.fields []
def absent := Data.tag 0 []
def present (v : Data) := Data.tag 1 [v]
def ok (v : Data) := Data.tag 0 [v]
def err (v : Data) := Data.tag 1 [v]
def previous := Data.tag 4 []
def flag (b : Bool) := Data.bits (if b then 1 else 0)

def frame (f : Frame) := Data.fields [.page f.page, .bits f.child]
def leafValue (t : Tip) := Data.fields [.page t.page, .bits t.pos, .bits t.len]
def fetcher := Data.closure .fetch [.shared .resolver, .shared .hint]
def query (bs : Bytes) := Data.shared (.bytes bs)

abbrev Regs := Nat → Option Data

def blank : Regs := fun _ => none

def set (s : Regs) (i : Nat) (v : Option Data) : Regs :=
  fun j => if j = i then v else s j

def put (s : Regs) (i : Nat) (v : Data) := set s i (some v)

def field : Data → Nat → Option Data
  | .fields xs, i | .tag _ xs, i | .closure _ xs, i => xs[i]?
  | _, _ => none

def readFields (v : Data) : List Nat → Option Data
  | [] => some v
  | i :: rest => do readFields (← field v i) rest

def load (s : Regs) (a : Address) : Option Data := do
  readFields (← s a.slot) a.fields

def writeFields (v value : Data) : List Nat → Option Data
  | [] => some value
  | i :: rest => do
    let child ← field v i
    let next ← writeFields child value rest
    match v with
    | .fields xs => some (.fields (xs.set i next))
    | .tag n xs => some (.tag n (xs.set i next))
    | _ => none

def save (s : Regs) (a : Address) (v : Data) : Option Regs := do
  some (put s a.slot (← writeFields (← s a.slot) v a.fields))

def deref (s : Regs) : Data → Option Data
  | .alias a => load s a
  | .shared v => some v
  | _ => none

def project (s : Regs) (v : Data) : List Projection → Option Data
  | [] => some v
  | .deref :: tail => do project s (← deref s v) tail
  | .field i :: tail => do project s (← field v i) tail
  | .variant n :: tail => do
    let .tag k _ := v | none
    if k = n then project s v tail else none
  | .index i :: tail => do
    let .raw _ _ tag := v | none
    let .bits 0 ← s i | none
    project s (.bits tag.toNat) tail

def read (s : Regs) (p : Place) : Option Data := do
  project s (← s p.slot) p.parts

-- Validate enum downcasts when constructing a mutable field borrow.
-- The projected bodies only dereference at the start of such a place.
def addressFields (v : Data) : List Projection → Option (List Nat)
  | [] => some []
  | .field i :: tail => do some (i :: (← addressFields (← field v i) tail))
  | .variant n :: tail => do
    let .tag k _ := v | none
    if k = n then addressFields v tail else none
  | _ => none

def address (s : Regs) (p : Place) : Option Address := do
  let (a, rest) ← match p.parts with
    | .deref :: tail => do
      let .alias a ← s p.slot | none
      some (a, tail)
    | parts => some (⟨p.slot, []⟩, parts)
  let path ← addressFields (← load s a) rest
  some ⟨a.slot, a.fields ++ path⟩

def assign (s : Regs) (p : Place) (v : Data) : Option Regs := do
  match p.parts with
  | [] => some (put s p.slot v)
  | .deref :: [.field 1] =>
    match ← s p.slot with
    | .element a i =>
      let .frames xs ← load s a | none
      let .bits child := v | none
      save s a (.frames (xs.modify i (fun old => ⟨old.page, child⟩)))
    | _ => save s (← address s p) v
  | _ => save s (← address s p) v

def operand (s : Regs) : Arg → Option Data
  | .copy p | .move p => read s p
  | .bits n => some (.bits n)
  | .unit => some unit
  | .text => some (.shared .text)
  | .asSlice => some .asSlice
  | .someFn => some .someFn
  | .ordering 255 => some (.shared (.ordering .less))
  | .ordering 0 => some (.shared (.ordering .equal))
  | .ordering 1 => some (.shared (.ordering .greater))
  | .ordering _ => none

def operands (s : Regs) : List Arg → Option (List Data)
  | [] => some []
  | x :: xs => do some ((← operand s x) :: (← operands s xs))

-- Each checked operation is followed by its MIR overflow assertion.
-- The successful path uses the mathematical result only after proving
-- the overflow bit false. The payload on overflow is unobservable.
def binary (op : Binary) (a b : Nat) : Data :=
  match op with
  | .add => .fields [.bits (a + b), .test (2 ^ 64 ≤ a + b)]
  | .sub => .fields [.bits (a - b), .test (a < b)]
  | .eq => .test (a = b)
  | .ne => .test (a ≠ b)
  | .lt => .test (a < b)
  | .gt => .test (b < a)
  | .ge => .test (b ≤ a)
  | .div => .bits (a / b)

def expression (s : Regs) : Expr → Option Data
  | .use arg _ => operand s arg
  | .borrow p false => do some (.shared (← read s p))
  | .borrow p true => do some (.alias (← address s p))
  | .discr p => do
    match ← read s p with
    | .tag n _ => some (.bits n)
    | .ordering .less => some (.bits 255)
    | .ordering .equal => some (.bits 0)
    | .ordering .greater => some (.bits 1)
    | _ => none
  | .len arg => do
    let .shared (.raw _ page _) ← operand s arg | none
    some (.bits page.length)
  -- Only the multimap projection admits division, always by two.
  | .binary .div a (.bits 2) => do
    let .bits i ← operand s a | none
    some (binary .div i 2)
  | .binary .div _ _ => none
  | .binary op a b => do
    let .bits i ← operand s a | none
    let .bits j ← operand s b | none
    some (binary op i j)
  | .aggregate none args => do some (.fields (← operands s args))
  | .aggregate (some n) args => do some (.tag n (← operands s args))
  | .closure f args => do some (.closure f (← operands s args))

def statements (s : Regs) : List Statement → Option Regs
  | [] => some s
  | .assign p e :: tail => do statements (← assign s p (← expression s e)) tail
  | .live i :: tail | .dead i :: tail => statements (set s i none) tail
  | .mention _ :: tail => statements s tail

end Scan
