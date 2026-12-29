-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnFrameSpec

namespace Update.Machine.Caller
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type}

-- Record how much of the event, drop and payment lists a prefix
-- consumes. The length of a payment is fixed by its call site.
inductive Spent (e : Engine σ) (a : Adapter σ τ) (c : Config)
    (id : Nat) (b : Direct.Instance) (init : Regs) (q : Schedule)
    (input : σ → Prop) : WorkerInv σ where
  | first {x} : input x →
    Spent e a c id b init q input 0 init q.events q.drops q.requests x
  | step {pc s es ds rs x t op j u tail rest z y path} :
    Spent e a c id b init q input pc s es ds rs x →
    Direct.step b.code pc s = some (t, op) →
    Take c q.effect t op es ds j u tail rest →
    Lead e id pc 0 x z → Segment e a.service (e.depth z) z y path →
    Spent e a c id b init q input j u tail rest (rs.drop (q.due op).length) y

-- Require each actual callback to agree with the primitive service
-- observations and charge exactly the physical publications it makes.
-- These checks apply to the segment found in the raw execution.
structure WorkerABI (e : Engine σ) (a : Adapter σ τ) (db : Direct.Backend τ)
    (c : Config) (id : Nat) (b : Direct.Instance) (init : Regs) (q : Schedule)
    (input : σ → Prop) : Prop where
  advance : ∀ pc s es ds rs x t op j u tail rest z,
    Spent e a c id b init q input pc s es ds rs x →
    Direct.step b.code pc s = some (t, op) →
    Take c q.effect t op es ds j u tail rest → Lead e id pc 0 x z →
    Stays e a.service z ∧ ∀ y path, Segment e a.service (e.depth z) z y path →
      Received e a c q z y path t u op ∧
      Settled a db c q op x z path rs (rs.drop (q.due op).length) ∧ Here e id j 0 y
  close : ∀ pc s rs x t v root z,
    Spent e a c id b init q input pc s [] [] rs x →
    Direct.step b.code pc s = some (t, .done v root) → Lead e id pc 0 x z →
    ReturnsAt e id z ∧ a.validExit z ∧
      a.abi.reg z 0 = some v ∧ a.abi.cell z = some root ∧
      rs = [] ∧ a.state z = a.state x

def Local (e : Engine σ) (a : Adapter σ τ) (db : Direct.Backend τ)
    (id : Nat) (m : Call.Method) (b : Direct.Instance) (init : Regs)
    (q : Schedule) (x : σ) :=
  let entry := fun y => y = x
  let inner := CalledFrom e a id m m.outer entry
  let worker := CalledFrom e a m.outer.target m m.inner inner
  FrameABI e a id m m.outer entry ∧
  FrameABI e a m.outer.target m m.inner inner ∧
  WorkerABI e a db m.config m.inner.target b init q worker

-- The call starts from the supplied query. Its state and arguments
-- describe this transaction. The ABI facts concern prefixes of this
-- same invocation. There is no successful path or result hypothesis.
def Connected (e : Engine σ) (id : Nat) (m : Call.Method) (b : Direct.Instance)
    (init : Regs) (db : Direct.Backend τ) (before : τ) (q : Schedule)
    (a : Adapter σ τ) (pages : Memory.Pages) (input : Query) (x : σ) :=
  a.state x = before ∧ m.outer.owner = account m.config slot ∧
  Memory.inputs input m.fixed = some m.args ∧
  (Memory.root e.program id input input.callerMem).map Memory.encode = some m.before ∧
  Local e (Memory.view e id m.config m.fixed
    a pages input q.requests) db id m b init q x

def Aligned (e : Engine σ) (id : Nat) (m : Call.Method) (b : Direct.Instance)
    (init : Regs) (db : Direct.Backend τ) (before : τ) (q : Schedule)
    (a : Adapter σ τ) (pages : Memory.Pages) (reply : Handler σ) (input : Query) :=
  match e.boot input with
  | .error _ => False
  | .ok x =>
    Connected e id m b init db before q { a with service := serve e reply } pages input x

-- A relational service may return any successor satisfying its
-- contract. Only an actual external call which the interpreter
-- cannot execute may use that transition.
def External (e : Engine σ) (service : Service σ) :=
  ∀ i x y, Called e x y i → service i x y → e.tick x = .fault .unsupported

-- Every returning execution satisfies the postcondition, even
-- when another permitted reply would lead to a different return.
def ByService (e : Engine σ) (id : Nat) (m : Call.Method) (b : Direct.Instance)
    (init : Regs) (db : Direct.Backend τ) (before : τ) (q : Schedule)
    (post : τ → Result → Prop) :=
  ∀ a pages input x, e.initial input x → External e a.service →
    Connected e id m b init db before q a pages input x →
    ∀ out, Run e a.service (.done (.returned out)) x →
      let held := a.held out.callerMem
      Direct.Run db m.config before q.requests held ∧
      post held (Memory.result pages e.program id input out) ∧
      Memory.Observes e.program id m.fixed pages input (db.read held) out

-- A successful invocation suffices under the local ABI contracts.
-- Derive the stack bounds, simulation and observable effects without
-- a separate depth measurement, trace or block invariant.
def FromReturn (e : Engine σ) (id : Nat) (m : Call.Method) (b : Direct.Instance)
    (init : Regs) (db : Direct.Backend τ) (before : τ) (q : Schedule)
    (post : τ → Result → Prop) :=
  DepthLaw e ∧
  ∀ a pages reply input, Aligned e id m b init db before q a pages reply input →
    ∀ n out, invoke e reply input n = some out →
      heights e reply input n = true ∧
      Prepared e id m b init db before q a pages reply input ∧
      (∀ k v, invoke e reply input k = some v → v = out) ∧
      let held := a.held out.callerMem
      Direct.Run db m.config before q.requests held ∧
      post held (Memory.result pages e.program id input out) ∧
      Memory.Observes e.program id m.fixed pages input (db.read held) out

end Update.Machine.Caller
