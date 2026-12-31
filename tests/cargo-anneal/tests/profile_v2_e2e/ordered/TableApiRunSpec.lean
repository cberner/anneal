-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiMir
import DispatchSpec

namespace TableApi
open Dispatch

-- A value projection, not an aliasing judgment. Reborrows share the
-- projected handle. Services receive the handle at each call, including
-- after a seek, rather than a copy of the page store or cursor state.
private def selectField (v : Data) : List Scan.Projection → Option Data
  | [] => some v
  | .deref :: ps => selectField v ps
  | .field i :: ps => do
    let .fields xs := v | none
    selectField (← xs[i]?) ps
  | .variant i :: ps => do
    let .tagged j xs := v | none
    if i = j then selectField (.fields xs) ps else none
  | _ => none

private def load (s : Regs) (p : Scan.Place) : Option Data := do
  selectField (← s p.slot) p.parts

private def arg (s : Regs) : Scan.Arg → Option Data
  | .copy p | .move p => load s p
  | .bits n => some (.word n)
  | .unit | .text | .someFn => some unit
  | _ => none

private def args (s : Regs) : List Scan.Arg → Option (List Data)
  | [] => some []
  | x :: xs => do return (← arg s x) :: (← args s xs)

private def expression (s : Regs) : Scan.Expr → Option Data
  | .use a _ => arg s a
  | .borrow p _ => load s p
  | .discr p => do
    let .tagged i _ ← load s p | none
    return .word i
  | .aggregate none xs => do return .fields (← args s xs)
  | .aggregate (some i) xs => do return .tagged i (← args s xs)
  | .binary op a b => do
    let .word i ← arg s a | none
    let .word j ← arg s b | none
    match op with
    | .eq => return .test (i = j)
    | .lt => return .test (i < j)
    | .gt => return .test (j < i)
    | .add => return .fields [.word (i + j), .test (2 ^ 64 ≤ i + j)]
    | .sub => return .fields [.word (i - j), .test (i < j)]
    | _ => none
  | _ => none

private def statements (s : Regs) : List Scan.Statement → Option Regs
  | [] => some s
  | .assign ⟨i, []⟩ x :: rest => do
    let v ← expression s x
    statements (put s i (some v)) rest
  | .assign ⟨1, [.deref, .field 4, .field 0]⟩ x :: rest => do
    -- A fresh mutable seek clears the position before fetching a page,
    -- then installs the new path and leaf on success.
    let .fields [root, pages, freed, track, .fields [_, a, b, c, d, e], k, v, t] ← s 1 | none
    let slot ← expression s x
    let state := Data.fields [slot, a, b, c, d, e]
    let owner := Data.fields [root, pages, freed, track, state, k, v, t]
    statements (put s 1 (some owner)) rest
  | .live i :: rest | .dead i :: rest => statements (put s i none) rest
  | .mention _ :: rest => statements s rest
  | _ => none

-- Only calls across the projection boundary consume replies. Rebuild
-- their arguments from the executing frame, in order. Recording both
-- the arguments and the result catches, for instance, a resolver
-- error followed by an extra clone or a seek to the wrong endpoint.
structure Event where
  service : Service
  inputs : List Data
  result : Data

structure State where
  replies : List Data
  past : List Event

abbrev Answer := Option (Data × State)
abbrev Invoke := Method → List Data → State → Answer

private def service (s : State) (op : Service) (vs : List Data) : Answer :=
  match op, vs with
  | .borrow, [x] | .deref, [x] | .arrayRef, [x] | .slice, [x]
  | .boundRef, [x] | .toVec, [x] | .residual, [x]
  | .optionRef, [x] | .take, [x] | .intoIter, [x] | .collect, [x]
    => some (x, s)
  | .rev, [x] => some (.fields [x], s)
  | .isNone, [.tagged 0 []] | .vecEmpty, [.vector []] => some (.word 1, s)
  | .isNone, [.tagged 1 [_]] | .vecEmpty, [.vector (_ :: _)] => some (.word 0, s)
  | .expect, [.tagged 1 [x], .fields []] => some (x, s)
  | .initial, [] => some (.fields [.tagged 0 [], .vector [], .word 0,
      .word 0, .tagged 0 [], .tagged 0 []], s)
  | .pairStart, [.fields [a, _]] => some (a, s)
  | .pairEnd, [.fields [_, b]] => some (b, s)
  | .halfStart, [.fields [a, _]] => some (.tagged 0 [a], s)
  | .halfEnd, [.fields [_, b]] => some (.tagged 1 [b], s)
  | .lifetime, [] => some (unit, s)
  | .branch, [.tagged 0 [x]] => some (.tagged 0 [x], s)
  | .branch, [.tagged 1 [e]] => some (.tagged 1 [.tagged 1 [e]], s)
  | .encode, [.word n] => some (.bytes (Spec.little 8 n), s)
  | .encode, [.bytes bs] => some (.bytes bs, s)
  | .length, [.bytes bs] => some (.word bs.length, s)
  | .cloneTx, _ | .clonePage, _ | .transaction, _ | .resolver, _
  | .get, _ | .first, _ | .last, _ | .len, _ | .fresh, _ | .range, _
  | .front, _ | .back, _ | .guard, _
  | .cloneResolver, _ | .newCursor, _ | .position, _ | .stepNext, _ | .stepPrev, _
  | .peekNext, _ | .peekPrev, _ | .newMut, _ | .seek, _ | .removeNext, _
  | .removePrev, _ | .merge, _ | .validate, _ | .newEdit, _ | .delete, _
  | .insert, _ | .width, _ | .adjacent, _ | .pending, _ | .getPage, _ | .descend, _
  | .makePath, _ | .mapParts, _ | .hasEntry, _ | .ensureRow, _ | .popLeaf, _ | .eraseSlot, _
  | .commitEdit, _ | .revNext, _ | .repair, _ => do
    let x :: xs := s.replies | none
    return (x, ⟨xs, ⟨op, vs, x⟩ :: s.past⟩)
  | _, _ => none

-- The FnOnce type determines the closure body. The frame receives its
-- actual environment and the payload only on the selected variant.
private def mapped (f : Invoke) (m : Method) (tag : Nat) (env x : Data)
    (s : State) : Answer := do
  let (v, t) ← f m [env, x] s
  return (.tagged tag [v], t)

private def invoke (f : Invoke) (s : State) : Site → List Data → Answer
  | .service op, vs => service s op vs
  | .invoke m, vs => f m vs s
  | .mapFunction _, [.tagged 0 [], .fields []] => some (.tagged 0 [], s)
  | .mapFunction m, [.tagged 1 [x], .fields []] => do
    let (v, t) ← f m [x] s
    return (.tagged 1 [v], t)
  | .mapOption _, [.tagged 0 [], _] => some (.tagged 0 [], s)
  | .mapOption m, [.tagged 1 [x], env] => mapped f m 1 env x s
  | .mapResult m, [.tagged 0 [x], env] => mapped f m 0 env x s
  | .bindResult m, [.tagged 0 [x], env] => f m [env, x] s
  | .mapResult _, [.tagged 1 [e], _] | .bindResult _, [.tagged 1 [e], _] =>
    some (.tagged 1 [e], s)
  | .mapBound _, [.tagged 2 [], _] => some (.tagged 2 [], s)
  | .mapBound m, [.tagged 0 [x], env] => mapped f m 0 env x s
  | .mapBound m, [.tagged 1 [x], env] => mapped f m 1 env x s
  | _, _ => none

private def branch (v fallback : Nat) : List (Nat × Nat) → Nat
  | [] => fallback
  | (test, next) :: rest => if v = test then next else branch v fallback rest

-- A deterministic segment stops at a symbolic comparison, return or
-- block boundary. Only an actual return can close a path. In particular
-- finite iteration below must reach the exit, not just consume a budget.
inductive Stop where
  | exit (v : Data) (locals : Regs) (state : State)
  | pause (pc : Nat) (locals : Regs) (state : State)
  | test (p : Prop) (yes no : Option Nat) (locals : Regs) (state : State)

def segment (f : Invoke) (code : List Block) :
    Nat → Nat → Regs → State → Option Stop
  | 0, pc, s, t => some (.pause pc s t)
  | n + 1, pc, s, t => do
    let b ← code[pc]?
    let r ← statements s b.statements
    match b.exit with
    | .done => return .exit (← r 0) r t
    | .jump next | .drop _ _ next => segment f code n next r t
    | .switch a cases fallback =>
      match ← arg r a with
      | .word v => segment f code n (branch v fallback cases) r t
      | .test p =>
        return .test p (some (branch 1 fallback cases)) (some (branch 0 fallback cases)) r t
      | _ => none
    | .call site xs dst next =>
      let (v, u) ← invoke f t site (← args r xs)
      segment f code n next (put r dst (some v)) u
    | .check a expected next =>
      let .test p ← arg r a | none
      return (.test p (if expected then some next else none)
        (if expected then none else some next) r t)
    | .dead | .abort _ => none

-- The wrappers have acyclic call graphs. The two structural bounds are
-- checked by reduction: neither a recursive call that runs out of depth
-- nor a segment that ends in a pause can produce a Run witness.
def execute : Nat → Invoke
  | 0 => fun _ _ _ => none
  | n + 1 => fun m vs s => do
    if vs.length = Mir.arity m then
      let code := Mir.code m
      let .exit v _ t ← segment (execute n) code code.length 0 (init vs) s | none
      return (v, t)
    else none

def Run (m : Method) (vs : List Data) (events : List Event) (out : Data) :=
  execute 12 m vs ⟨events.map Event.result, []⟩ =
    some (out, ⟨[], events.reverse⟩)

def part (m : Method) := segment (execute 11) (Mir.code m)

inductive Path (m : Method) (v : Data) (last : State) : Nat → Regs → State → Prop where
  -- Regs is a function. Re-express a frame after a back edge only
  -- after proving equality at *every* local, including drop flags.
  | same {pc s r t} (eq : ∀ i, s i = r i) (rest : Path m v last pc r t) :
      Path m v last pc s t
  | done {pc s t r} (n : Nat) (ret : part m n pc s t = some (.exit v r last)) :
      Path m v last pc s t
  | more {pc s t next r u} (n : Nat) (step : part m n pc s t = some (.pause next r u))
      (rest : Path m v last next r u) : Path m v last pc s t
  | yes {pc s t p next other r u} (n : Nat)
      (step : part m n pc s t = some (.test p (some next) other r u))
      (guard : p) (rest : Path m v last next r u) : Path m v last pc s t
  | no {pc s t p other next r u} (n : Nat)
      (step : part m n pc s t = some (.test p other (some next) r u))
      (guard : ¬p) (rest : Path m v last next r u) : Path m v last pc s t

def Returns (m : Method) (vs : List Data) (events : List Event) (out : Data) :=
  vs.length = Mir.arity m ∧ Path m out ⟨[], events.reverse⟩ 0 (init vs)
    ⟨events.map Event.result, []⟩

end TableApi
