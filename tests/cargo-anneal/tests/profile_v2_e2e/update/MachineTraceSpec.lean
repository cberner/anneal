-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineStepSpec

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Dispatch TreeFlow Public

variable {σ : Type}

-- Stop at the first return to the caller's depth. Retain the actual
-- transitions so both views of a finish callback use this invocation.
inductive Next (e : Engine σ) (service : Service σ) (x y : σ) : Prop where
  | tick : e.tick x = .step y → Next e service x y
  | external {id} : Called e x y id → service id x y → Next e service x y

inductive Segment (e : Engine σ) (service : Service σ) (depth : Nat) :
    σ → σ → List (σ × σ) → Prop where
  | stop {x y} : Next e service x y → e.depth y = depth →
    Segment e service depth x y [(x, y)]
  | more {x y z path} : Next e service x y → depth < e.depth y →
    Segment e service depth y z path →
    Segment e service depth x z ((x, y) :: path)

-- There is a single mutable child. Its first state and the state
-- after its return belong to this call, not to a second invocation
-- with equal arguments. No other child can install a new root.
structure Edge (σ : Type) where
  entry : σ
  resumed : σ

def Child (e : Engine σ) (a : Layout σ) (edge : Edge σ) (x y : σ)
    (id : Nat) (change : Option Data) : Prop :=
  e.tick x = .step edge.entry ∧ Here e id 0 0 edge.entry ∧
  y = edge.resumed ∧ a.cell y = change

-- None of the direct wrapper calls takes a page, two mutable cursors
-- and a span. That particular signature has a different calling rule.
def Ordinary : List Data → Prop
  | [.page _, .alias _, .alias _, _] => False
  | _ => True

inductive Boundary (e : Engine σ) (a : Layout σ) (service : Service σ)
    (ctl : Nat) (x y : σ) (id : Nat) (change : Option Data) :
    List (Edge σ) → Prop where
  | child {edge} : id = ctl → Child e a edge x y id change →
    Boundary e a service ctl x y id change [edge]
  | other {path} : id ≠ ctl → Segment e service (e.depth x) x y path →
    a.cell y = a.cell x →
    Boundary e a service ctl x y id change []

-- `links` records only the mutable child, `calls` every direct
-- call. The block, statement count, successor and return are all
-- inspected on this execution. No projected block trace is an input.
inductive Steps (e : Engine σ) (a : Layout σ) (service : Service σ)
    (id : Nat) (b : Body) (env : Bindings) (last : StepResult σ TerminalOut) :
    Nat → σ → Regs → List (Edge σ) → Call.Return → Prop where
  | jump {pc bb x s z t y next u links r} :
    b.basicBlocks[pc]? = some bb →
    Prefix e a id pc 0 bb.statements x s z t →
    e.tick z = .step y → Jump a y t bb.terminator next u →
    Steps e a service id b env last next y u links r →
    Steps e a service id b env last pc x s links r
  | invoke {pc bb x s z t callee ops dst next vs args v change y here links r} :
    b.basicBlocks[pc]? = some bb →
    Prefix e a id pc 0 bb.statements x s z t →
    bb.terminator = .call callee ops ⟨dst, []⟩ (some next) .unreachable →
    operands t ops = some vs → Ordinary vs → actuals t vs = some args →
    a.args z ops = some args → env.call callee args = some (v, change) →
    a.reg y dst = some v → Boundary e a service env.controller z y callee change here →
    Steps e a service id b env last next y (resumeAt t dst v change) links r →
    Steps e a service id b env last pc x s (here ++ links)
      { r with calls := .call callee args v :: r.calls }
  | done {pc bb x s z t v} :
    b.basicBlocks[pc]? = some bb →
    Prefix e a id pc 0 bb.statements x s z t →
    bb.terminator = .return_ → t 0 = some v → a.reg z 0 = some v →
    a.reg z 1 = t 1 → a.cell z = read t slot → e.tick z = last →
    Steps e a service id b env last pc x s []
      ⟨[], v, a.reg z 1, a.cell z⟩

end Update.Machine
