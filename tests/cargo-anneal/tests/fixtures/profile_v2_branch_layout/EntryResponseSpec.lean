-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryCheckSpec

namespace Direct
open Dispatch Spec TreeFlow TreeFlow.Grow TreeFlow.RemovePath PageLog PlanDelete

-- A callback receives only its current arguments. In particular
-- BtreeHeader::new has no access to the entry's return register or
-- mutable root cell. Run its captured block with an inert outer cell.
def constructor (byte : Bool) :=
  if byte then ByteProgram.body_44 else WordProgram.body_44

def newHeader (byte : Bool) : List Data → Option Data
  | [p, sum, n] =>
    let locals := pack [(1, p), (2, sum), (3, n), (1000, absent)]
    match step (Calls.fromBody byte (constructor byte)).code 0 locals with
    | some (_, .done ret _) => some ret
    | _ => none
  | _ => none

def HeaderLaw (byte : Bool) (p : Trusted.MirAst.Program) :=
  p.bodies[44]? = some (constructor byte) ∧
  (constructor byte).argumentCount = 3 ∧ (constructor byte).isExternal = false ∧
  ∀ page sum n, newHeader byte [page, sum, n] = some (.fields [page, sum, n])

-- Neither final register is an input to callback validation.
-- Check an answer only against the local contract for that callee
-- and argument list. Calls are free to occur in any order, or to
-- be absent. The proof below derives the complete ordered trace.
structure Observation where
  effect : Option Data
  events : List Event
  drops : List Data
  result : Data
  root : Data

def Observation.Ran (o : Observation) (c : Config) (b : Instance) (init : Regs) :=
  Execute c b.code o.effect 0 init o.events o.drops o.result o.root

def Answers (byte : Bool) (localCalls : List Event) (publish : Option Data)
    (events : List Event) (effect : Option Data) :=
  ∀ id args value, Event.call id args value ∈ events →
    (id = Site.finish → effect = publish) ∧
    (if Nat.beq id Site.newRoot then newHeader byte args = some value
     else ∀ x, Event.call id args x ∈ localCalls → value = x)

def Observation.Accepts (o : Observation) (byte : Bool) (localCalls : List Event)
    (publish : Option Data) :=
  Answers byte localCalls publish o.events o.effect

-- The constructor is evaluated separately from page-store calls.
-- This predicate is proved for the reference paths, never assumed
-- of a caller-provided execution.
def Constructors (byte : Bool) : List Event → Prop
  | [] => True
  | .call id xs y :: rest =>
    if Nat.beq id Site.newRoot then
      newHeader byte xs = some y ∧ Constructors byte rest
    else Constructors byte rest
  | _ :: rest => Constructors byte rest

def Observation.Matches (o : Observation) (es : List Event) (ds : List Data)
    (out root : Data) :=
  o.events = es ∧ o.drops = ds ∧ o.result = out ∧ o.root = root

end Direct
