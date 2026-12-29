-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativeDataSpec

namespace Native
open Trusted.MirAst

-- Generated drop glue may release a record field or only the active
-- variant of a nested enum. Retain every field, move, copy, discriminant,
-- release callee and continuation. Number temporaries by binding order
-- along a path so the two profiles can use different local numbers.
inductive Source where
  | original (p : Address)
  | saved (binding : Nat) (path : List Part)

inductive Glue where
  | raw (p : Address) (pc : Nat)
  | copy (p : Source) (rest : Glue)
  | move (p : Source) (rest : Glue)
  | send (callee : Nat) (p : Source) (rest : Glue)
  | someCase (p : Source) (present absent : Glue)
  | done (pc : Nat)
  -- A source shape outside the reviewed drop plans cannot match a
  -- projected block. The native projection never returns this case.
  | unknown

def source (limit : Nat) (env : List Nat) (p : Place) : Option Source := do
  let a ← address p
  if a.slot < limit then return .original a
  let i := env.idxOf a.slot
  if i < env.length then some (.saved i a.parts) else none

-- Split at the first assignment to an auxiliary local. The caller must
-- consume the entire suffix, in order, as drop glue or a callback shim.
def splitCode (limit : Nat) :
    List StatementKind → List StatementKind × List StatementKind
  | [] => ([], [])
  | x :: xs =>
    let extra := match x with
      | .assign p _ => decide (limit ≤ p.localId)
      | _ => false
    if extra then ([], x :: xs) else
      let parts := splitCode limit xs
      (x :: parts.1, parts.2)

def fresh (limit : Nat) (env : List Nat) (i : Nat) :=
  decide (limit ≤ i) && !(env.contains i)

-- All generated switches in these programs test variant 1. Inspect
-- both arms, even when they rejoin before reaching the original code.
def glue (release : Nat → Bool) (blocks : List BasicBlock)
    (original limit : Nat) :
    Nat → List Nat → List StatementKind → TerminatorKind → Option Glue
  | 0, _, _, _ => none
  | fuel+1, env, xs, term => do
    let follow (pc : Nat) : Option Glue := do
      if pc < original then return .done pc
      let b ← blocks[pc]?
      if b.cleanup then none else
        glue release blocks original limit fuel env b.statements b.terminator
    match xs, term with
    | .assign ⟨i, []⟩ (.use (.copy p)) :: tail, _ =>
      if fresh limit env i then
        return .copy (← source limit env p)
          (← glue release blocks original limit fuel (env ++ [i]) tail term)
      else none
    | .assign ⟨i, []⟩ (.use (.move p)) :: tail, _ =>
      if fresh limit env i then
        return .move (← source limit env p)
          (← glue release blocks original limit fuel (env ++ [i]) tail term)
      else none
    | [.assign ⟨i, []⟩ (.discriminant p)], .switchInt (.copy ⟨j, []⟩) arms =>
      let [(tag, next)] := arms.branches | none
      if fresh limit env i && i == j && tag.toNat == 1 then
        return .someCase (← source limit env p) (← follow next) (← follow arms.otherwise)
      else none
    | [], .call id [.move ⟨i, []⟩] ⟨dst, []⟩ (some next) .unreachable =>
      if release id && fresh limit env dst then
        return .send id (← source limit env ⟨i, []⟩) (← follow next)
      else none
    | _, _ => none

-- The FnMut shim reborrows the environment and unpacks a single argument.
-- Recover the caller's operands only for this exact temporary sequence.
def unpack (limit : Nat) (stmts : List StatementKind)
    (args : List Operand) : Option (List Arg) := do
  let [.move ⟨env, []⟩, .move ⟨item, []⟩] := args | none
  let .assign ⟨a, []⟩ (.use (.move ⟨p, [.field 0 _]⟩)) ::
      .assign ⟨b, []⟩ (.ref .shared ⟨r, [.deref]⟩) ::
      .assign ⟨c, []⟩ (.use (.move receiver)) :: [] := stmts.reverse | none
  if env = b ∧ item = a ∧ r = c ∧ limit ≤ a ∧ limit ≤ b ∧ limit ≤ c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ p < limit ∧ receiver.localId < limit then
    some [.move (← address receiver), .move ⟨p, []⟩]
  else none

end Native
