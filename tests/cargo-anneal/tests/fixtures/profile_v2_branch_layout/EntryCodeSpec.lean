-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirAst

namespace Direct

-- A value and control-flow projection of the pinned entry bodies.
-- Index locals by their original MIR numbers. Keep references to
-- places, variant projections, checked arithmetic, drop flags, call
-- destinations, and explicit writes through the root reference.
-- All branches in this fragment use panic=abort.
inductive Selector where
  | deref
  | field (index : Nat)
  | variant (index : Nat)

structure Address where
  base : Nat
  path : List Selector

inductive Arg where
  | unit
  | bits (value : Nat)
  | copy (source : Address)
  | move (source : Address)

inductive Expression where
  | use (src : Arg) (retag : Bool)
  | borrow (source : Address) (mutable : Bool)
  | variant (source : Address)
  | fields (tag : Option Nat) (args : List Arg)
  | add (x y : Arg)
  | sub (x y : Arg)

inductive Statement where
  | bind (dst : Address) (source : Expression)
  | live (i : Nat)
  | dead (i : Nat)
  | mention (source : Address)
  | nop

-- Only a resolved call to one of these concrete implementations
-- can be classified as a library or page-store operation.
inductive Target where
  | branch
  | residual
  | isNone
  | isSome
  | tracking
  | len
  | width
  | getPage
  | descendInsert
  | descendDelete
  | finish
  | newBranch
  | pushChild
  | pushKey
  | buildBranch
  | newRoot
  | newLeaf
  | pushPair
  | buildLeaf
  | writtenMemory
  | newLeafView
  | firstValue
  | number
  | writableGuard
  | release

inductive End where
  | jump (next : Nat)
  | return_
  | dead
  | drop (source : Address) (next : Nat)
  | switch (test : Arg) (arms : List (Nat × Nat)) (defaultPC : Nat)
  | check (test : Arg) (expected : Bool) (next : Nat)
  | call (f : Target) (args : List Arg) (dst next : Nat)

structure Block where
  code : List Statement
  exit : End

-- Each instance comes from a checked projection of a body and
-- a table identifying its direct callees in the same program.
structure Instance where
  identity : String
  count : Nat
  locals : Nat
  code : List Block

end Direct
