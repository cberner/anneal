-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirAst
import Spec

namespace Dispatch
open Trusted.MirAst Spec

-- Value projection of the caller, between calls. Keep the order of
-- fields and variants, integer operands, checked results and iterator
-- state. References are transparent except for a mutable local updated
-- by next. Tokens distinguish the buffers granted by the allocator.
-- This layer concerns the arguments supplied to the writers. It has no
-- rules for borrow validity, allocation identity or destructor effects.
inductive Data where
  | word (n : Nat)
  | signed (i : Int)
  | column (w : Option Nat)
  | test (p : Prop)
  | fields (items : List Data)
  | tagged (index : Nat) (items : List Data)
  | emptyVec (capacity : Nat)
  | filled (n fill : Nat)
  | vector (items : List Data)
  | buffer (cap : Nat) (items : List Data)
  | windows (items : List Data)
  | bytes (xs : Bytes)
  -- A page is named by its initial contents. The caller can inspect
  -- its tag on entry. The byte proofs thread its contents through
  -- later writes, while the projected handle retains its identity.
  | page (initial : Bytes)
  | token (i : Nat)
  | range (start stop : Nat)
  | alias (i : Nat)

abbrev Regs := Nat → Option Data

def put (s : Regs) (i : Nat) (v : Option Data) : Regs :=
  fun j => if j = i then v else s j

def read (s : Regs) : Data → Option Data
  | .alias i => s i
  | v => some v

def access (s : Regs) (v : Data) : List ProjectionElem → Option Data
  | [] => some v
  | .deref :: ps => do access s (← read s v) ps
  | .index i :: ps => do
    let .word j ← s i | none
    match v with
    | .page xs => access s (.word (← xs[j]?).toNat) ps
    | .vector vs => access s (← vs[j]?) ps
    | _ => none
  | .downcast d :: ps => do
    let v : Data := match v with
      | .column none => .tagged 0 []
      | .column (some n) => .tagged 1 [.word n]
      | x => x
    let .tagged i vs := v | none
    if d = i then access s (.fields vs) ps else none
  | .field i _ :: ps => do
    let vs ← match v with
      | .fields xs => some xs
      | .range lo hi => some [.word lo, .word hi]
      | _ => none
    access s (← vs[i]?) ps
  | _ => none

def atPlace (s : Regs) (p : Place) : Option Data := do
  access s (← s p.localId) p.projection

def operand (s : Regs) : Operand → Option Data
  | .copy p | .move p => atPlace s p
  | .constant ⟨.int .isize true, .scalar bits⟩ =>
    let n := bits.toNat
    if n < 2 ^ 63 then some (.signed (Int.ofNat n))
    else if n < 2 ^ 64 then some (.signed (Int.ofNat n - 2 ^ 64))
    else none
  | .constant ⟨_, .scalar bits⟩ => some (.word bits.toNat)
  | .constant ⟨_, .rodataRef [.init n] 0 0 none⟩ => some (.word n.toNat)
  | .constant ⟨.ref .shared (.array (.int .isize false) 0), .rodataRef [] 3 0 none⟩ =>
    some (.vector [])
  | .constant ⟨_, .zeroSized⟩ => some (.fields [])
  | _ => none

def operands (s : Regs) : List Operand → Option (List Data)
  | [] => some []
  | o :: rest => do some ((← operand s o) :: (← operands s rest))

def binary (op : BinOp) (x y : Nat) : Option Data :=
  match op with
  | .eq => some (.test (x = y))
  | .gt => some (.test (y < x))
  | .ne => some (.test (x ≠ y))
  | .le => some (.test (x ≤ y))
  | .ge => some (.test (y ≤ x))
  | .lt => some (.test (x < y))
  | .addWithOverflow =>
    some (.fields [.word (x + y), .test (2 ^ 64 ≤ x + y)])
  | .subWithOverflow =>
    some (.fields [.word (x - y), .test (x < y)])
  | .mulWithOverflow =>
    some (.fields [.word (x * y), .test (2 ^ 64 ≤ x * y)])
  -- The page decoder checks both shift counts before shifting its
  -- unsigned words. The corresponding Path.check keeps those guards.
  | .shr => some (.word (Nat.shiftRight x y))
  | .bitAnd => some (.word (Nat.land x y))
  | .div => if y = 0 then none else some (.word (Nat.div x y))
  | _ => none

def representable (i : Int) := -(2 ^ 63) ≤ i ∧ i < 2 ^ 63

def signedPair (z : Int) :=
  Data.fields [.signed z, .test (¬representable z)]

def arithmetic (op : BinOp) (a b : Data) : Option Data :=
  match a, b with
  | .word x, .word y => binary op x y
  | .signed x, .signed y =>
    match op with
    | .subWithOverflow => some (signedPair (x - y))
    | .addWithOverflow => some (signedPair (x + y))
    | .eq => some (.test (x = y))
    | .le => some (.test (x ≤ y))
    | _ => none
  | _, _ => none

def expr (s : Regs) : Rvalue → Option Data
  | .use o | .useRetag o => operand s o
  | .cast .intToInt o (.int .i8 false) => do
    let .word n ← operand s o | none
    some (.word (Nat.mod n (2 ^ 8)))
  | .cast .intToInt o (.int .i32 false) => do
    let .word n ← operand s o | none
    some (.word (Nat.mod n (2 ^ 32)))
  | .cast .intToInt o (.int .isize false) => do
    let .word n ← operand s o | none
    some (.word (Nat.mod n (2 ^ 64)))
  | .cast .intToInt o (.int .i64 false) => do
    let .word n ← operand s o | none
    some (.word n)
  | .fakeAddressOf p => atPlace s p
  | .unaryOp .neg op => do
    let .signed x ← operand s op | none
    some (.signed (-x))
  | .unaryOp .ptrMetadata op => do
    match ← operand s op with
    | .page xs => some (.word xs.length)
    | .vector vs => some (.word vs.length)
    | _ => none
  | .aggregateArray (.int .isize false) ops => do
    some (.vector (← operands s ops))
  | .cast .unsize o (.ref .shared (.slice (.int .isize false))) => do
    let .vector vs ← operand s o | none
    some (.vector vs)
  | .aggregateOption 0 _ none => some (.tagged 0 [])
  | .aggregateOption 1 _ (some v) => do some (.tagged 1 (← operands s [v]))
  | .ref .mut ⟨i, []⟩ => do
    let _ ← s i
    some (.alias i)
  | .ref .mut ⟨i, [.deref]⟩ => s i
  | .ref _ p => atPlace s p
  | .aggregateRange _ x y => do
    let .word a ← operand s x | none
    let .word b ← operand s y | none
    some (.range a b)
  | .aggregateTuple ops | .aggregateStruct _ ops => do
    some (.fields (← operands s ops))
  | .aggregateAdtEnum _ i ops => do
    some (.tagged i (← operands s ops))
  | .discriminant p => do
    match ← atPlace s p with
    | .column none => some (.word 0)
    | .column (some _) => some (.word 1)
    | .tagged i _ => some (.word i)
    | _ => none
  | .binaryOp op a b => do
    arithmetic op (← operand s a) (← operand s b)
  | _ => none

def statements (s : Regs) : List StatementKind → Option Regs
  | [] => some s
  | .nop :: rest | .placeMention _ :: rest => statements s rest
  | .storageLive i :: rest | .storageDead i :: rest =>
    statements (put s i none) rest
  | .assign ⟨i, []⟩ rv :: rest => do
    statements (put s i (some (← expr s rv))) rest
  -- The builder receiver is the sole mutable argument. A field
  -- assignment updates its projected value in place.
  | .assign ⟨1, [.deref, .field j _]⟩ rv :: rest => do
    let .fields xs ← s 1 | none
    let _ ← xs[j]?
    let ys := xs.set j (← expr s rv)
    statements (put s 1 (some (.fields ys))) rest
  | .assign ⟨i, [.deref]⟩ rv :: rest => do
    let .alias j ← s i | none
    let _ ← s j
    statements (put s j (some (← expr s rv))) rest
  | _ => none

end Dispatch
