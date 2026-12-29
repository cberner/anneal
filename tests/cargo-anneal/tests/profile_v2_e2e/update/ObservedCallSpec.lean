-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicRunSpec
import UpdateRunSpec

namespace Update.Call
open Spec Dispatch TreeFlow Public

-- Two nested wrappers run around the mutator. The recipient supplies
-- the registers at return as observations, including missing registers.
structure Return where
  calls : List Event
  value : Data
  owner : Option Data
  cell : Option Data

structure Visit where
  reply : Data
  children : List Data
  controller : Direct.Observation
  inner : Return
  outer : Return

structure Layer where
  body : Trusted.MirAst.Body
  target : Nat
  owner : Data

structure Method where
  fixed : Bool
  config : Config
  before : Data
  args : List Data
  inner : Layer
  outer : Layer

-- Use the same body indices to identify raw replies in live frames.
def putWorker (fixed : Bool) := if fixed then 84 else 46
def putHelper (fixed : Bool) := if fixed then 34 else 31
def cutWorker (fixed : Bool) := if fixed then 86 else 85
def cutHelper (fixed : Bool) := if fixed then 37 else 36

def put (fixed : Bool) (c : Config) (before : Data) (k v : Bytes) : Method :=
  ⟨fixed, c, before, [Point.asValue fixed k, Point.asValue fixed v],
    ⟨forward fixed, putWorker fixed, operation c slot⟩,
    ⟨insertBody fixed, putHelper fixed, account c slot⟩⟩

def cut (fixed : Bool) (c : Config) (before : Data) (k : Bytes) : Method :=
  ⟨fixed, c, before, [Point.asValue fixed k],
    ⟨backward fixed, cutWorker fixed, operation c slot⟩,
    ⟨removeBody fixed, cutHelper fixed, account c slot⟩⟩

def Layer.run (l : Layer) (m : Method) (ret cell : Data) (r : Return) :=
  Walk l.body ⟨m.fixed, m.config, l.target, ret, cell⟩ 0
    (frame l.owner m.before m.args) r.calls r.value r.owner r.cell

-- Each caller receives the actual result and root of the inner call.
-- There is no expected return, guard, owner or final root parameter.
def Method.run (m : Method) (b : Direct.Instance) (init : Regs)
    (ps : Option (List Data → Prop)) (localCalls : Data → List Event)
    (publish : Option Data) (x : Visit) :=
  (match ps with
   | some stack => stack (x.reply :: x.children)
   | none => x.reply = unit ∧ x.children = []) ∧
  x.controller.Ran m.config b init ∧
  x.controller.Accepts (!m.fixed) (localCalls x.reply) publish ∧
  m.inner.run m x.controller.result x.controller.root x.inner ∧
  ∃ cell, x.inner.cell = some cell ∧ m.outer.run m x.inner.value cell x.outer

def Method.returns (m : Method) (x : Visit) (answer ret old cell : Data) :=
  x.reply = answer ∧ x.controller.result = ret ∧ x.controller.root = cell ∧
    x.inner.value = ret ∧ x.inner.cell = some cell ∧
    x.inner.owner = some m.inner.owner ∧ x.outer.owner = some m.outer.owner ∧
    x.outer.cell = some cell ∧ x.outer.value = success old

def Enabled {α : Type} (runs : α → Prop) (accept : α → Prop) :=
  (∃ x, runs x) ∧ ∀ x, runs x → accept x

-- The old value is read from the object observed by the caller while
-- its source is still available, including a delayed erase.
def Reads (fixed : Bool) (db : Store) (ret : Data) : Option Bytes → Prop
  | none => ret = success absent
  | some v => ∃ g, ret = success (present g) ∧ Guard.Reads fixed g v ∧
      Guard.value db g = some v

end Update.Call
