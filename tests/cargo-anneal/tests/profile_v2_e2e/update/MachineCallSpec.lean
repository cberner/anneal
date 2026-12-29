-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineEntrySpec

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public

variable {σ : Type}

-- The controller is called by the helper, which is called by
-- BtreeMut. Every successful path must cross both edges exactly once.
structure Invocation (σ : Type) where
  query : Query
  start : σ
  helper : Edge σ
  worker : Edge σ
  output : Out
  finish : List Event

-- Check the entry registers of both wrappers and the third frame.
-- In the latter the key and value have been encoded. Slot 1000 in
-- the ghost state names the root, not a local of the Rust function.
def Opened (a : Layout σ) (s : σ) (l : Call.Layer) (m : Call.Method) :=
  a.reg s 1 = some l.owner ∧ a.cell s = some m.before ∧
    ∀ i v, m.args[i]? = some v → a.reg s (i + 2) = some v

def Loaded (a : Layout σ) (s : σ) (init : Regs) :=
  a.reg s 1 = init 1 ∧ a.reg s 2 = init 2 ∧ a.reg s 3 = init 3 ∧
    a.cell s = init 1000

-- A local ABI rule for the single return instruction. The returned
-- memory must expose the root seen just before the frame was popped.
-- No particular header, result, guard payload or length is required.
def Leave (e : Engine σ) (a : Layout σ) (entry : Nat) :=
  ∀ s pc i out, Here e entry pc i s → e.tick s = .done (.returned out) →
    a.returned out = a.reg s 0 ∧ a.header out.callerMem = a.cell s

def Installed (e : Engine σ) (entry : Nat) (m : Call.Method) (b : Direct.Instance) :=
  e.program.entryDefId = entry ∧ CodeAt e entry m.outer.body ∧
  CodeAt e m.outer.target m.inner.body ∧ Matches e m.fixed m.inner.target b

-- Order the native segments from the call site inwards. Only the
-- actual inner result and cell can cross each return edge.
def Successful (e : Engine σ) (a : Layout σ) (service : Service σ) (entry : Nat)
    (m : Call.Method) (b : Direct.Instance) (init : Regs)
    (r : Invocation σ) (x : Call.Visit) :=
  e.initial r.query r.start ∧
  Opened a r.start m.outer m ∧ Opened a r.helper.entry m.inner m ∧
  Loaded a r.worker.entry init ∧
  (∃ cell, x.inner.cell = some cell ∧
    Steps e a service entry m.outer.body
      ⟨m.fixed, m.config, m.outer.target, x.inner.value, cell⟩
      (.done (.returned r.output)) 0 r.start
      (frame m.outer.owner m.before m.args) [r.helper] x.outer) ∧
  Steps e a service m.outer.target m.inner.body
    ⟨m.fixed, m.config, m.inner.target, x.controller.result, x.controller.root⟩
    (.step r.helper.resumed) 0 r.helper.entry
    (frame m.inner.owner m.before m.args) [r.worker] x.inner ∧
  Path e a service m.config m.inner.target b x.controller.effect r.worker.resumed
    0 r.worker.entry init x.controller.events x.controller.drops
    r.finish x.controller.result x.controller.root

def Observed (e : Engine σ) (a : Layout σ) (service : Service σ)
    (r : Invocation σ) (x : Call.Visit) :=
  e.initial r.query r.start ∧ Run e service (.done (.returned r.output)) r.start ∧
    a.returned r.output = some x.outer.value ∧
    a.header r.output.callerMem = x.outer.cell

-- These are the local replies used by the checked M2 controller.
-- The stack must deliver the child tuple, including any split.
-- The finish controller may publish the supplied effect. These
-- replies give no proposed public return.
def Replies (m : Call.Method) (stack : Option (List Data → Prop))
    (calls : Data → List Event) (publish : Option Data) (x : Call.Visit) :=
  (match stack with
   | some ps => ps (x.reply :: x.children)
   | none => x.reply = unit ∧ x.children = []) ∧
  x.controller.Accepts (!m.fixed) (calls x.reply) publish

def Bridge (e : Engine σ) (entry : Nat) (m : Call.Method) (b : Direct.Instance) :=
  Installed e entry m b ∧
  ∀ a service init r x, Leave e a entry →
    Successful e a service entry m b init r x →
    Observed e a service r x ∧
    ∀ stack calls publish, Replies m stack calls publish x →
      m.run b init stack calls publish x

def insertId (fixed : Bool) := if fixed then 7 else 6
def removeId (fixed : Bool) := if fixed then 11 else 10

def Both (entry : Nat) (m : Call.Method) (b : Direct.Instance) :=
  Bridge (sequential entry) entry m b ∧ Bridge (borrows entry) entry m b

def Connected (fixed : Bool) (ins del : Direct.Instance) :=
  (∀ c before k v, Both (insertId fixed) (Call.put fixed c before k v) ins) ∧
    ∀ c before k, Both (removeId fixed) (Call.cut fixed c before k) del

end Update.Machine
