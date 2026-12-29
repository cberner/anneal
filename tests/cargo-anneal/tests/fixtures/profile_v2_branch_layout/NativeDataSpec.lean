-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirAst

namespace Native
open Trusted.MirAst

-- The compiler views used in these functional proofs retain rustc's
-- original storage marks, drop flags, tags and instance names. Compare
-- them to the executable capture on the values that cross each block.
-- Both views keep field numbers, enum variants, actual operands, checked
-- arithmetic and their destinations. The comparison abstracts retags,
-- type annotations, regions, assertion text and zero-sized witnesses.
-- This is a check on the projection, not a memory or aliasing theorem.
inductive Part where
  | deref
  | field (n : Nat)
  | variant (n : Nat)
  | index (n : Nat)

structure Address where
  slot : Nat
  parts : List Part

inductive Arg where
  | copy (p : Address)
  | move (p : Address)
  | bits (n : Nat)
  | byteRef (n : Nat)
  | unit
  | text

inductive Expr where
  | use (x : Arg)
  | borrow (p : Address) (mutable : Bool)
  | metadataPtr (p : Address)
  | variant (p : Address)
  | len (x : Arg)
  | widen (x : Arg)
  | unsize (x : Arg)
  | binary (op : BinOp) (x y : Arg)
  | fields (variant : Option Nat) (fields : List Arg)

-- Both storage markers clear a register in the value interpreter.
-- Retain the operation, local and ordering alongside the writes.
inductive Instruction where
  | assign (p : Address) (rhs : Expr)
  | live (slot : Nat)
  | dead (slot : Nat)
  | nop

abbrev Code := List Instruction

def collect {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => do some ((← f x) :: (← collect f xs))

def part : ProjectionElem → Option Part
  | .deref => some .deref
  | .field i _ => some (.field i)
  | .downcast i => some (.variant i)
  | .index i => some (.index i)
  | _ => none

def address (p : Place) : Option Address := do
  some ⟨p.localId, ← collect part p.projection⟩

def arg : Operand → Option Arg
  | .copy p => do some (.copy (← address p))
  | .move p => do some (.move (← address p))
  | .constant ⟨_, .scalar n⟩ => some (.bits n.toNat)
  | .constant ⟨.unit, .zeroSized⟩ => some .unit
  | .constant ⟨.ref .shared .str, .rodataRef _ _ _ _⟩ => some .text
  | .constant ⟨.ref .shared _, .rodataRef [.init b] _ 0 none⟩ => some (.byteRef b.toNat)
  | _ => none

def expr : Rvalue → Option Expr
  | .use x | .useRetag x => do some (.use (← arg x))
  | .ref .shared p => do some (.borrow (← address p) false)
  | .ref .mut p => do some (.borrow (← address p) true)
  | .fakeAddressOf p => do some (.metadataPtr (← address p))
  | .discriminant p => do some (.variant (← address p))
  | .unaryOp .ptrMetadata x => do some (.len (← arg x))
  | .cast .intToInt x (.int .isize false) => do some (.widen (← arg x))
  | .cast .unsize x (.ref .shared (.slice (.int .i8 false))) =>
    do some (.unsize (← arg x))
  | .binaryOp op x y => do some (.binary op (← arg x) (← arg y))
  | .aggregateTuple xs | .aggregateStruct _ xs =>
    do some (.fields none (← collect arg xs))
  | .aggregateRange _ x y => do some (.fields none [← arg x, ← arg y])
  | .aggregateAdtEnum _ i xs => do some (.fields (some i) (← collect arg xs))
  | .aggregateOption i _ none => some (.fields (some i) [])
  | .aggregateOption i _ (some x) => do some (.fields (some i) [← arg x])
  | _ => none

-- Include every assignment to an original local, including writes through
-- references. Temporaries after the last original local implement drop
-- glue, panic arguments and closure calling conventions.
def code (limit : Nat) : List StatementKind → Option Code
  | [] => some []
  | .assign p x :: xs => do
    if p.localId < limit then
      some (.assign (← address p) (← expr x) :: (← code limit xs))
    else none
  | .storageLive i :: xs => do return .live i :: (← code limit xs)
  | .storageDead i :: xs => do return .dead i :: (← code limit xs)
  | .placeMention _ :: xs | .nop :: xs => do return .nop :: (← code limit xs)
  | _ => none

end Native
