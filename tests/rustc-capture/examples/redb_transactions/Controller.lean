-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Init.Data.List.Basic
import Init.Data.String.Basic

namespace Flow

-- Observe the calls, branches, field writes and drops of a controller
-- in Runtime(PostCleanup) order. No Rust source rewriting or assumed
-- stubs. The generated bodies are untrusted specification inputs. The
-- correspondence of this projection to rustc is a separate obligation
-- checked by rerunning the pinned observer in main.rs.
--
-- Values identify origins. An address names a path through the handle.
-- Heap contents stay abstract. A store remains an observable event,
-- and a subsequent use names that location. Move validity, memory safety,
-- monomorphization, liveness and successful non-panicking assertions
-- belong to the environment. A contract for a call must apply to the
-- indicated receiver, arguments and instantiation.

inductive Projection where
  | field (n : Nat)
  | index (slot : Nat)
  | first

structure Place where
  base : Nat
  fields : List Projection

inductive Arg where
  | read (p : Place)
  | lit (n : Nat)
  | name (s : String)

inductive Rhs where
  | use (a : Arg)
  | mutRef (p : Place)
  | tag (p : Place)
  | op (s : String) (args : List Arg)

inductive Statement where
  | bind (n : Nat) (v : Rhs)
  | store (p : Place) (v : Rhs)

inductive Edge where
  | call (name : String) (args : List Arg) (dest : Nat) (target : Option Nat)
  | check (test : Arg) (expected : Bool) (target : Nat)
  | drop (p : Place) (target : Nat)
  | switch (test : Arg) (arms : List (Nat × Nat)) (other : Nat)
  | jump (target : Nat)
  | done
  | unreachable

structure Block where
  statements : List Statement
  edge : Edge

structure Body where
  path : String
  arity : Nat
  blocks : List (List Block)

inductive Value where
  | input (i : Nat)
  | result (block : Nat)
  | field (x : Value) (i : Nat)
  | index (x i : Value)
  | lit (n : Nat)
  | name (s : String)
  | tag (x : Value)
  | op (s : String) (args : List Value)

inductive Event where
  | call (block : Nat) (name : String) (args : List Value)
  | branch (x : Value) (arm : Nat)
  | check (x : Value) (expected : Bool)
  | store (atPlace value : Value)
  | drop (x : Value)
  | returned (x : Value)
  | stopped (block : Nat)

abbrev Env := Nat → Value

def put (e : Env) (i : Nat) (v : Value) : Env :=
  fun j => bif j == i then v else e j

def get (e : Env) (p : Place) :=
  p.fields.foldl (fun v step =>
    match step with
    | .field i => .field v i
    | .index i => .index v (e i)
    | .first => .index v (.lit 0)) (e p.base)

def arg (e : Env) : Arg → Value
  | .read p => get e p
  | .lit n => .lit n
  | .name s => .name s

def eval (e : Env) : Rhs → Value
  | .use a => arg e a
  | .mutRef p => get e p
  | .tag p => .tag (get e p)
  | .op s args => .op s (args.map (arg e))

abbrev Log := List Event → List Event

def assignments (e : Env) (events : Log) :
    List Statement → Env × Log
  | [] => (e, events)
  | .bind i rhs :: rest => assignments (put e i (eval e rhs)) events rest
  | .store p rhs :: rest =>
    assignments e (fun tail => events (.store (get e p) (eval e rhs) :: tail)) rest

def select (n other : Nat) : List (Nat × Nat) → Nat
  | [] => other
  | (k, dest) :: xs => if n = k then dest else select n other xs

-- The observer emits groups of 16 consecutive blocks. Index in two
-- steps so large controllers reduce within the kernel's depth limit.
def fetch (b : Body) (pc : Nat) : Option Block :=
  b.blocks[pc / 16]?.bind fun group => group[pc % 16]?

inductive Step where
  | next (pc : Nat) (env : Env) (decisions : List Nat) (log : Log)
  | done (out : List Event) (env : Env)
  | failed

-- A literal drop flag already determines the edge. Reject conflicting
-- choices even when both edges could reach the same return block.
def possible (test : Value) (choice : Nat) :=
  match test with
  | .lit n => n == choice
  | _ => true

-- An oracle supplies discriminants only for actual forks. Keep each test,
-- supplied outcome and successor in the path calculation. A missing edge,
-- leftover decision, early exit or exhausted fuel cannot prove a trace.
def step (b : Body) (stop : Option Nat) (pc : Nat) (e : Env)
    (decisions : List Nat) (events : Log) : Step :=
  if stop = some pc then
    if decisions.isEmpty then .done (events [.stopped pc]) e else .failed
  else
    match fetch b pc with
    | none => .failed
    | some block =>
      let (env, log) := assignments e events block.statements
      let emit := fun event tail => log (event :: tail)
      match block.edge with
      | .jump t => .next t env decisions log
      | .call name args dest (some t) =>
        let event := Event.call pc name (args.map (arg env))
        .next t (put env dest (.result pc)) decisions (emit event)
      | .call _ _ _ none | .unreachable => .failed
      | .check test ok t =>
        .next t env decisions (emit (.check (arg env test) ok))
      | .drop p t => .next t env decisions (emit (.drop (get env p)))
      | .switch test arms other =>
        if arms.all (fun kv => kv.2 == other) then
          .next other env decisions log
        else
          match decisions with
          | [] => .failed
          | k :: rest =>
            let condition := arg env test
            if possible condition k then
              .next (select k other arms) env rest (emit (.branch condition k))
            else .failed
      | .done =>
        if decisions.isEmpty && stop.isNone then
          .done (log [.returned (env 0)]) env
        else .failed

-- Double the step budget. Force a checkpoint between the two runs
-- to keep kernel reduction shallow. Stop on an error or a return.
def twice (f : Step → Step) (s : Step) :=
  match f s with
  | .next t e ds log => f (.next t e ds log)
  | result => result

def run (b : Body) (stop : Option Nat) (initial : Step) : Step :=
  let advance := fun s => match s with
    | Step.next t f rest log => step b stop t f rest log
    | other => other
  let eight := twice (twice (twice advance))
  let sixtyFour := twice (twice (twice eight))
  twice (twice (twice sixtyFour)) initial

def resume (b : Body) (stop : Option Nat) (initial : Step) :
    Option (List Event) :=
  match run b stop initial with
  | .done events _ => some events
  | _ => none

-- Check the origins of live locals at the join between two slices.
def origins (b : Body) (first last : Nat) (ds locals : List Nat) :=
  match run b (some last) (.next first .input ds id) with
  | .done _ env => some (locals.map env)
  | _ => none

def trace (b : Body) (decisions : List Nat) : Option (List Event) :=
  resume b none (.next 0 .input decisions id)

-- For a slice, inputs name the incoming locals. Both ends are actual block
-- indices. This also permits checking one turn of a loop separately.
def slice (b : Body) (first last : Nat) (decisions : List Nat) :=
  resume b (some last) (.next first .input decisions id)

-- Step over the loop head once before stopping at the back edge.
def turn (b : Body) (head : Nat) (decisions : List Nat) :=
  resume b (some head) (step b none head .input decisions id)

-- origins stops on entry to the head. For a loop invariant, observe
-- the named locals on return to the head after one entire iteration.
def turnOrigins (b : Body) (head : Nat) (ds locals : List Nat) :=
  match run b (some head) (step b none head .input ds id) with
  | .done _ env => some (locals.map env)
  | _ => none

-- Common Rust control-flow patterns. The number on a result is the
-- block that produced it. Field zero of a Continue or Break is its
-- payload. Result::branch is total and preserves that payload.
def payload (i : Nat) : Value := .field (.result i) 0

def component (i k : Nat) : Value := .field (payload i) k

def member (i k : Nat) : Value := .field (.input i) k

def cloned (i : Nat) (x : Value) : Event :=
  .call i "core::clone::Clone::clone" [x]

def deref (i : Nat) (x : Value) : Event :=
  .call i "core::ops::Deref::deref" [x]

def derefMut (i : Nat) (x : Value) : Event :=
  .call i "core::ops::DerefMut::deref_mut" [x]

def locked (i : Nat) (x : Value) : Event :=
  .call i "sync::spin::Mutex::<T>::lock" [x]

def checkedLock (i k : Nat) : Event :=
  .call i "error::LockResultExt::or_poisoned" [.result k]

def tried (i k : Nat) : Event :=
  .call i "core::ops::Try::branch" [.result k]

def arm (i n : Nat) : Event := .branch (.tag (.result i)) n

def errorExit (i k : Nat) : Event :=
  .call i "core::ops::FromResidual::from_residual" [payload k]

def unit : Value := .name "()"

def ok (x : Value) : Event := .returned (.op "core::prelude::v1::Ok" [x])

def err (x : Value) : Event := .returned (.op "core::prelude::v1::Err" [x])

def pair (a b : Value) : Value := .op "tuple" [a, b]

def just (x : Value) : Value := .op "core::prelude::v1::Some" [x]

end Flow
