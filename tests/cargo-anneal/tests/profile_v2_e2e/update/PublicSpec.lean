-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteCodeSpec
import TableApiEditSpec

namespace Update.Public
open Spec Dispatch TreeFlow TreeFlow.Grow Trusted.MirAst

-- The public receiver and both helper frames share the controller's
-- root cell. Keep that reference in field two of BtreeMut, and in
-- field zero of MutateHelper, until the final return.
def slot := Data.alias 1000

def frame (owner before : Data) (args : List Data) :=
  Dispatch.put (init (owner :: args)) 1000 (some before)

def ExitAt (b : Body) (owner : Data → Data) (after reply : Data)
    (pc : Nat) (s : Regs) :=
  ∃ t, step b pc s = some (t, .done reply) ∧ t 1 = some (owner slot) ∧
    (read t slot).map owner = some (owner after)

-- Resume the caller with the two outputs of the same invocation.
-- In particular an unchanged receiver cannot witness a root split.
def Resume (b : Body) (owner : Data → Data) (before after : Data)
    (id : Nat) (args : List Data) (answer reply : Data) (tail : List Event)
    (pc : Nat) (s : Regs) :=
  ∃ t dst next,
    step b pc s = some (t, .invoke id args dst next) ∧
    t 1 = some (owner slot) ∧ t 1000 = some before ∧
    Dispatch.Path b (fun _ => False) (ExitAt b owner after reply)
      next (Dispatch.put (Dispatch.put t 1000 (some after)) dst (some answer)) tail

-- The constructor must receive the original slot by reborrow.
-- Dispatch.actuals reads the referent when preparing call arguments,
-- so also inspect the loan before that conversion.
def Outer (fixed : Bool) (c : Config) (b : Body) (loan : Nat)
    (before after : Data) (id : Nat) (args : List Data)
    (answer reply : Data) (tail : List Event) :=
  let op := operation c slot
  Setup fixed c slot ∧
  ∃ t dst next,
    step b 0 (frame (account c slot) before args) =
      some (t, .invoke (helperId fixed) (loans c before) dst next) ∧
    t loan = some slot ∧
    Resume b (account c) before after id (op :: args) answer reply tail
      next (Dispatch.put t dst (some op))

def Through (c : Config) (b : Body) (before after : Data)
    (args : List Data) (es : List Event)
    (id : Nat) (raw : List Data) (answer : Data) :=
  Dispatch.Path b (fun _ => False)
    (Resume b (operation c) before after id
      (operation c slot :: raw) answer answer [])
    0 (frame (operation c slot) before args) es

-- Carry the same receiver and reply through the outer table method.
-- This keeps the old guard tied to the slot used for cardinality.
-- Returns checks the result and the final root for every execution
-- with these callback answers. The same pair resumes both callers.
def Insert (fixed : Bool) (c : Config) (b : Direct.Instance)
    (before after : Data) (k v : Bytes) (old : Data) :=
  let args := [Point.asValue fixed k, Point.asValue fixed v]
  let answer := success (.fields [old, guard 0])
  let raw : List Data := [.bytes k, .bytes v]
  let drop := if fixed then 35 else 32
  (∃ es ds, Direct.Returns c b (initial c (.bytes k) (.bytes v) before)
    none es ds answer after) ∧
  Encoded fixed k ∧ Encoded fixed v ∧
  Through c (forward fixed) before after args
    [encode fixed k, encode fixed v] (if fixed then 84 else 46) raw answer ∧
  Trace (if fixed then WriteMir.body_35 else WriteMir.body_32)
    [guard 0] [] unit ∧
  Outer fixed c (insertBody fixed) 5 before after
    (if fixed then 34 else 31) args answer (success old)
    [release, .call drop [guard 0] unit, .call 17 [.token 0] unit, finish] ∧
  TableApi.Insert fixed c before k v old

def Remove (fixed : Bool) (c : Config) (b : Direct.Instance)
    (before after : Data) (k : Bytes) (old : Data) :=
  let args := [Point.asValue fixed k]
  let answer := success old
  (∃ effect es ds, Direct.Returns c b (Driver.initial c k true before)
    effect es ds answer after) ∧
  Encoded fixed k ∧
  Through c (backward fixed) before after args [encode fixed k]
    (if fixed then 86 else 85) [.bytes k, .word 1] answer ∧
  Outer fixed c (removeBody fixed) 4 before after
    (if fixed then 37 else 36) args answer answer [release, finish] ∧
  TableApi.Remove fixed c before k old

end Update.Public
