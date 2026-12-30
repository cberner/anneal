-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Controller

-- A second input to the transaction specification. Capture regenerates
-- these declarations in the same compiler session as the selected unit.
-- Keep types (rustc TypeIds, modulo regions), projections, moves, borrows,
-- retags, lifetimes and call instances through the last typed event.
-- A type fingerprint identifies an observation. It grants no permission
-- to cast, read, write or compare two types for Rust type checking.
namespace MirView

abbrev Ty := Nat

inductive Field where
  | deref
  | variant (i : Nat)
  | field (i : Nat) (ty : Ty)
  | index (slot : Nat)
  | first

structure Place where
  base : Nat
  fields : List Field

inductive Input where
  | move (p : Place)
  | copy (p : Place)
  | scalar (ty : Ty) (bits : Nat)
  | constant (ty : Ty) (name : String)

inductive Expr where
  | use (a : Input) (retag : Bool)
  | borrow (kind : String) (mutable : Bool) (p : Place)
  | copyForDeref (p : Place)
  | rawPtr (kind : String) (p : Place)
  | cast (kind : String) (a : Input) (ty : Ty)
  | repeatArray (a : Input) (count : String)
  | binary (op : String) (a b : Input)
  | unary (op : String) (a : Input)
  | tag (p : Place)
  | aggregate (variant : String) (ty : Ty) (args : List Input)

inductive Statement where
  | assign (dest : Place) (value : Expr)
  | live (i : Nat)
  | dead (i : Nat)
  | mention (p : Place)

-- The item type includes the generic arguments. In particular the two
-- Try::branch sites of a block need not use the same Result type.
structure Function where
  path : String
  item : Ty

inductive Edge where
  | call (func : Function) (args : List Input) (dest : Nat) (target : Option Nat)
  | check (test : Input) (ok : Bool) (target : Nat) (kind : String) (args : List Input)
  | drop (p : Place) (target : Nat) (replace : Bool)
  | switch (test : Input) (arms : List (Nat × Nat)) (other : Nat)
  | jump (target : Nat)
  | done
  | unreachable

structure Block where
  statements : List Statement
  edge : Edge

structure Body where
  func : Function
  arity : Nat
  locals : List Ty
  blocks : List (List Block)

-- Erasure gives the specification already used for calls and slices.
-- Deref and variant select the same origin. The native trace below
-- keeps both operations so their validity remains a Rust obligation.
def fields : List Field → List Flow.Projection
  | [] => []
  | .deref :: rest | .variant _ :: rest => fields rest
  | .field n _ :: rest => .field n :: fields rest
  | .index i :: rest => .index i :: fields rest
  | .first :: rest => .first :: fields rest

def place (p : Place) : Flow.Place := ⟨p.base, fields p.fields⟩

def input : Input → Flow.Arg
  | .move p | .copy p => .read (place p)
  | .scalar _ n => .lit n
  | .constant _ s => .name s

def expr : Expr → Flow.Rhs
  | .use a _ => .use (input a)
  | .borrow _ true p => .mutRef (place p)
  | .copyForDeref p | .borrow _ false p => .use (.read (place p))
  | .rawPtr k p => .op ("RawPtr(" ++ k ++ ")") [.read (place p)]
  | .cast k a _ => .op ("Cast(" ++ k ++ ")") [input a]
  | .repeatArray a n => .op ("Repeat(" ++ n ++ ")") [input a]
  | .binary op a b => .op op [input a, input b]
  | .unary op a => .op op [input a]
  | .tag p => .tag (place p)
  | .aggregate name _ args => .op name (args.map input)

def statements : List Statement → List Flow.Statement
  | [] => []
  | .assign ⟨i, []⟩ v :: rest => .bind i (expr v) :: statements rest
  | .assign ⟨i, f :: fs⟩ v :: rest =>
    .store (place ⟨i, f :: fs⟩) (expr v) :: statements rest
  | _ :: rest => statements rest

def edge : Edge → Flow.Edge
  | .call f args d t => .call f.path (args.map input) d t
  | .check a ok t _ _ => .check (input a) ok t
  | .drop p t _ => .drop (place p) t
  | .switch test arms other => .switch (input test) arms other
  | .jump t => .jump t
  | .done => .done
  | .unreachable => .unreachable

def block (b : Block) : Flow.Block := ⟨statements b.statements, edge b.edge⟩

def project (b : Body) : Flow.Body :=
  ⟨b.func.path, b.arity, b.blocks.map (List.map block)⟩

end MirView
