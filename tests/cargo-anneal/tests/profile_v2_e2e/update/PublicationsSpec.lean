-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableSpec

namespace Update.Machine.Publications
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog Caller

variable {σ τ : Type}


-- Assign publications to the event that returns from the service.
-- The root writer has a distinct event even when it builds no page.
def writes (q : Schedule) : Event → List Request
  | .call id _ _ =>
    if Nat.beq id Site.finish then q.root else q.due (.call id [] 0 0)
  | _ => []

def Complete (q : Schedule) := q.requests = q.events.flatMap (writes q)

-- The worker visits blocks, returns from calls and processes drops.
-- Its ABI keeps no list of remaining publications.
inductive Arrived (e : Engine σ) (a : Adapter σ τ) (c : Config)
    (id : Nat) (b : Direct.Instance) (init : Regs) (q : Schedule)
    (input : σ → Prop) : Nat → Regs → List Event → List Data → σ → Prop where
  | first {x} : input x →
    Arrived e a c id b init q input 0 init q.events q.drops x
  | step {pc s es ds x t op j u tail rest z y path} :
    Arrived e a c id b init q input pc s es ds x →
    Direct.step b.code pc s = some (t, op) →
    Take c q.effect t op es ds j u tail rest →
    Lead e id pc 0 x z → Segment e a.service (e.depth z) z y path →
    Arrived e a c id b init q input j u tail rest y

-- Only the publications made during this callback have to match.
-- In particular the return rule has no premise about publications.
structure Worker (e : Engine σ) (a : Adapter σ τ) (db : Direct.Backend τ)
    (c : Config) (id : Nat) (b : Direct.Instance) (init : Regs) (q : Schedule)
    (input : σ → Prop) : Prop where
  advance : ∀ pc s es ds x t op j u tail rest z,
    Arrived e a c id b init q input pc s es ds x →
    Direct.step b.code pc s = some (t, op) →
    Take c q.effect t op es ds j u tail rest → Lead e id pc 0 x z →
    Stays e a.service z ∧ ∀ y path, Segment e a.service (e.depth z) z y path →
      Received e a c q z y path t u op ∧ a.state z = a.state x ∧
      Pays a db c path ∧ path.flatMap a.published = q.due op ∧ Here e id j 0 y
  close : ∀ pc s x t v root z,
    Arrived e a c id b init q input pc s [] [] x →
    Direct.step b.code pc s = some (t, .done v root) → Lead e id pc 0 x z →
    ReturnsAt e id z ∧ a.validExit z ∧
      a.abi.reg z 0 = some v ∧ a.abi.cell z = some root ∧ a.state z = a.state x

def Local (e : Engine σ) (a : Adapter σ τ) (db : Direct.Backend τ)
    (id : Nat) (m : Call.Method) (b : Direct.Instance) (init : Regs)
    (q : Schedule) (x : σ) :=
  let entry := fun y => y = x
  let inner := CalledFrom e a id m m.outer entry
  let worker := CalledFrom e a m.outer.target m m.inner inner
  FrameABI e a id m m.outer entry ∧
  FrameABI e a m.outer.target m m.inner inner ∧
  Worker e a db m.config m.inner.target b init q worker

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

end Update.Machine.Publications
