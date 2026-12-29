-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteMir
import LookupSpec
import TreeFlowSpec
import FlowVectorSpec

namespace Update
open Spec Dispatch TreeFlow PlanDelete Trusted.MirAst

-- The root slot carries its original value into the controller. The
-- helper borrows that slot, the allocator, the local release list and
-- the tracker. Only the first of these carries map state. The release
-- queue and the transaction guard have distinct identities.
def account (c : Config) (before : Data) :=
  Data.fields [allocator c, .token 4, before, .fields [.token 8],
    .token 5, tracking, unit, unit]

def witness := Data.fields [unit]
def loans (c : Config) (before : Data) := [before, allocator c, .token 5, tracking]

def operation (c : Config) (before : Data) :=
  Data.fields (loans c before ++ [unit, unit, witness])

def helperId (fixed : Bool) := if fixed then 33 else 29
def create (fixed : Bool) := if fixed then WriteMir.body_33 else WriteMir.body_29
def release := Event.call 15 [.token 8, .token 5] unit
def finish := Event.call 16 [witness] unit
def start (fixed : Bool) (c : Config) (before : Data) :=
  Event.call (helperId fixed) (loans c before) (operation c before)

def Setup (fixed : Bool) (c : Config) (before : Data) :=
  Trace WriteMir.body_30 [] [] witness ∧
  Trace (create fixed) (loans c before) [.call 30 [] witness]
    (operation c before) ∧
  Trace WriteMir.body_16 [witness] [] unit

def insertBody (fixed : Bool) :=
  if fixed then WriteMir.body_7 else WriteMir.body_6
def removeBody (fixed : Bool) :=
  if fixed then WriteMir.body_11 else WriteMir.body_10
def forward (fixed : Bool) :=
  if fixed then WriteMir.body_34 else WriteMir.body_31
def backward (fixed : Bool) :=
  if fixed then WriteMir.body_37 else WriteMir.body_36
def encoding (fixed : Bool) :=
  if fixed then WriteMir.body_27 else WriteMir.body_23

def encode (fixed : Bool) (k : Bytes) :=
  Event.call (if fixed then 27 else 23) [Point.asValue fixed k] (.bytes k)

def Encoded (fixed : Bool) (k : Bytes) :=
  Trace (encoding fixed) [Point.asValue fixed k] [] (.bytes k)

-- The two wrapper calls must return the controller's previous value.
-- The caller releases the new editable guard only after reconciling
-- the local and shared lists. PageMut's drop is a store operation.
def Inserted (fixed : Bool) (c : Config) (before : Data) (k v : Bytes)
    (prior : Data) :=
  let a := Point.asValue fixed k
  let b := Point.asValue fixed v
  let out := success (.fields [prior, guard 0])
  let op := operation c before
  let drop := if fixed then 35 else 32
  Setup fixed c before ∧ Encoded fixed k ∧ Encoded fixed v ∧
  Trace (forward fixed) [op, a, b]
    [encode fixed k, encode fixed v,
     .call (if fixed then 84 else 46) [op, .bytes k, .bytes v] out] out ∧
  Trace (if fixed then WriteMir.body_35 else WriteMir.body_32)
    [guard 0] [] unit ∧
  Trace (insertBody fixed) [account c before, a, b]
    [start fixed c before, .call (if fixed then 34 else 31) [op, a, b] out,
     release, .call drop [guard 0] unit, .call 17 [.token 0] unit, finish]
    (success prior)

-- delete selects single-key removal with in-place updates enabled.
-- The previous value guard, if present, goes to the caller.
def Removed (fixed : Bool) (c : Config) (before : Data) (k : Bytes)
    (prior : Data) :=
  let key := Point.asValue fixed k
  let op := operation c before
  let out := success prior
  Setup fixed c before ∧ Encoded fixed k ∧
  Trace (backward fixed) [op, key]
    [encode fixed k, .call (if fixed then 86 else 85)
      [op, .bytes k, .word 1] out] out ∧
  Trace (removeBody fixed) [account c before, key]
    [start fixed c before, .call (if fixed then 37 else 36) [op, key] out,
     release, finish] out

def readTable (cached slot : Data) :=
  Point.receiver absent cached slot

def lenBody (fixed : Bool) := if fixed then WriteMir.body_1 else WriteMir.body_0

def Count (fixed : Bool) (slot : Data) (n : Nat) :=
  (slot = absent ∧ n = 0 ∧
    Trace (lenBody fixed) [readTable absent slot] [] (success (.word n))) ∨
  (∃ p sum, slot = present (header p sum n) ∧
    Trace (if fixed then WriteMir.body_19 else WriteMir.body_18)
      [unit, header p sum n] [] (.word n) ∧
    ∀ cached, Trace (lenBody fixed) [readTable cached slot]
      [.call (if fixed then 19 else 18) [unit, header p sum n] (.word n)]
      (success (.word n)))

end Update
