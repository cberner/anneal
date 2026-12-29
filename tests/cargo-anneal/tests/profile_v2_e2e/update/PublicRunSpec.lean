-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicSpec

namespace Update.Public
open Spec Dispatch TreeFlow TreeFlow.Grow Trusted.MirAst

-- Each wrapper forwards one mutable call. Its reply includes both
-- the return value and the new contents of the caller's root cell.
-- The other callees either read a value or release temporary state.
structure Bindings where
  fixed : Bool
  config : Config
  controller : Nat
  result : Data
  after : Data

def Bindings.call (a : Bindings) (id : Nat) (args : List Data) :
    Option (Data × Option Data) :=
  if Nat.beq id a.controller then some (a.result, some a.after)
  else if Nat.beq id (helperId a.fixed) then
    some (operation a.config slot, none)
  else if Nat.beq id (if a.fixed then 27 else 23) then
    match a.fixed, args with
    | true, [.word n] => some (.bytes (little 8 n), none)
    | false, [.bytes xs] => some (.bytes xs, none)
    | _, _ => none
  else if Nat.beq id 15 || Nat.beq id 16 || Nat.beq id 17 ||
      Nat.beq id (if a.fixed then 35 else 32) then some (unit, none)
  else none

def resumeAt (s : Regs) (dst : Nat) (v : Data) (change : Option Data) :=
  let t := match change with
    | some root => Dispatch.put s 1000 (some root)
    | none => s
  Dispatch.put t dst (some v)

-- Neither the call order nor the final receiver is an input. Record
-- even missing final registers, so a lost loan cannot pass silently.
inductive Walk (b : Body) (a : Bindings) :
    Nat → Regs → List Event → Data → Option Data → Option Data → Prop where
  | jump {pc s t next es v receiver root} :
    step b pc s = some (t, .jump next) →
    Walk b a next t es v receiver root → Walk b a pc s es v receiver root
  | call {pc s t id args dst next value change es v receiver root} :
    step b pc s = some (t, .invoke id args dst next) →
    a.call id args = some (value, change) →
    Walk b a next (resumeAt t dst value change) es v receiver root →
    Walk b a pc s (.call id args value :: es) v receiver root
  | done {pc s t v} :
    step b pc s = some (t, .done v) →
    Walk b a pc s [] v (t 1) (read t slot)

def Checked (b : Body) (a : Bindings) (owner : Data) (before : Data)
    (args : List Data) (calls : List Event) (v : Data) :=
  let s := frame owner before args
  Walk b a 0 s calls v (some owner) (some a.after) ∧
  ∀ es y r q, Walk b a 0 s es y r q →
    es = calls ∧ y = v ∧ r = some owner ∧ q = some a.after

def Put (fixed : Bool) (c : Config) (before after : Data) (k v : Bytes)
    (old : Data) :=
  let args := [Point.asValue fixed k, Point.asValue fixed v]
  let answer := success (.fields [old, guard 0])
  let op := operation c slot
  let inner := if fixed then 84 else 46
  let outer := if fixed then 34 else 31
  Checked (forward fixed) ⟨fixed, c, inner, answer, after⟩ op before args
    [encode fixed k, encode fixed v, .call inner [op, .bytes k, .bytes v] answer]
    answer ∧
  Checked (insertBody fixed) ⟨fixed, c, outer, answer, after⟩
    (account c slot) before args
    [.call (helperId fixed) (loans c before) op,
     .call outer (op :: args) answer, release,
     .call (if fixed then 35 else 32) [guard 0] unit,
     .call 17 [.token 0] unit, finish] (success old)

def Cut (fixed : Bool) (c : Config) (before after : Data) (k : Bytes)
    (old : Data) :=
  let args := [Point.asValue fixed k]
  let answer := success old
  let op := operation c slot
  let inner := if fixed then 86 else 85
  let outer := if fixed then 37 else 36
  Checked (backward fixed) ⟨fixed, c, inner, answer, after⟩ op before args
    [encode fixed k, .call inner [op, .bytes k, .word 1] answer] answer ∧
  Checked (removeBody fixed) ⟨fixed, c, outer, answer, after⟩
    (account c slot) before args
    [.call (helperId fixed) (loans c before) op,
     .call outer (op :: args) answer, release, finish] answer

def Controllers (fixed : Bool) (c : Config) :=
  (∀ before after k v old, Point.typed fixed k → Point.typed fixed v →
    Put fixed c before after k v old) ∧
  ∀ before after k old, Point.typed fixed k → Cut fixed c before after k old

end Update.Public
