-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Controller

namespace Flow

-- Focus a trace on the operations relevant to one protocol. The walk
-- still follows *all* intervening calls and decisions, including error
-- edges. A call outside the protocol needs a frame contract for its
-- effects on shared state. Its result retains its block number.
def focus (sites : List Nat) (e : Event) : Bool :=
  match e with
  | .call i _ _ => sites.contains i
  | .store _ _ | .returned _ | .stopped _ => true
  | _ => false

-- For Result-returning controllers, keep the decision and the source
-- and destination of every residual. Successful returns must be Ok(()).
-- A returned call result must originate at the conversion of a tested
-- Break payload. A block number alone carries no success information.
def control (sites : List Nat) (e : Event) :=
  match e with
  | .branch _ _ | .call _ "core::ops::Try::branch" _
  | .call _ "core::ops::FromResidual::from_residual" _ => true
  | _ => focus sites e

def broke (log : List Event) (branch : Nat) :=
  (log.any fun e => match e with
    | .call k "core::ops::Try::branch" [.result _] => k == branch
    | _ => false) &&
  log.any fun e => match e with
    | .branch (.tag (.result k)) 1 => k == branch
    | _ => false

-- true indicates an error. Reject unmatched returns and all other
-- shapes, including a residual for a different, successful call.
def reply (log : List Event) : Option Bool :=
  match log.getLast? with
  | some (.returned (.op "core::prelude::v1::Ok" [.op "tuple" []])) =>
    some false
  | some (.returned (.result ret)) =>
    let forwarded := log.any fun e => match e with
      | .call k "core::ops::FromResidual::from_residual" [.field (.result b) 0] =>
        k == ret && broke log b
      | _ => false
    if forwarded then some true else none
  | _ => none

def events (b : Body) (choices sites : List Nat) :=
  (trace b choices).map (List.filter (focus sites))

def sectionEvents (b : Body) (first last : Nat) (choices sites : List Nat) :=
  (slice b first last choices).map (List.filter (focus sites))

def exitEvents (b : Body) (first : Nat) (choices sites : List Nat) :=
  (resume b none (.next first .input choices id)).map (List.filter (focus sites))

-- Check *all* blocks for stores or calls of a named service. In
-- particular a second, unexamined mutation on a failure edge cannot
-- be hidden by selecting a successful path.
def locate (test : Block → Bool) : List (List Block) → Nat → List Nat
  | [], _ => []
  | group :: tail, base =>
    let step := fun (s : Nat × List Nat) (b : Block) =>
      (s.1 + 1, if test b then s.1 :: s.2 else s.2)
    (group.foldl step (base, [])).2.reverse ++ locate test tail (base + 16)

def stores (b : Body) :=
  locate (fun block => block.statements.any fun s => match s with
    | .store _ _ => true
    | _ => false) b.blocks 0

def sites (b : Body) (callee : String) :=
  locate (fun block => match block.edge with
    | .call name _ _ _ => name == callee
    | _ => false) b.blocks 0

def field (i k : Nat) : Value := .field (.result i) k

def unwrap (i j : Nat) : Event :=
  .call i "core::result::Result::<T, E>::unwrap" [.result j]

def drop (i : Nat) (v : Value) : Event :=
  .call i "core::mem::drop" [v]

def returnedUnit : Event := ok (.op "tuple" [])

def nothing : Value := .op "core::prelude::v1::None" []

end Flow
