-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DescentTraceSpec
import PublicationsSpec

namespace Update.Descent
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
open Public Machine.Caller
open Machine.Publications (Arrived)

-- Require the local event interface for nonrecursive operations.
-- On descent only the operands, observed returns, continuation
-- semantics and actual service publications are inputs.
def Checked (fixed : Bool) (c : Config) (k : Bytes) (d : Subcall)
    (e : Engine σ) (a : Adapter σ τ) (q : Schedule)
    (z y : σ) (path : List (σ × σ)) (t u : Regs) (op : Direct.Transfer) :=
  let ordinary := Received e a c q z y path t u op ∧
    path.flatMap a.published = q.due op
  match op with
  | .call id xs dst _ =>
    if recursive id then
      Incoming e a.abi z xs ∧ Delivery fixed c k e a d path dst y
    else ordinary
  | _ => ordinary

structure Worker (fixed : Bool) (k : Bytes) (d : Subcall)
    (e : Engine σ) (a : Adapter σ τ) (db : Direct.Backend τ)
    (c : Config) (id : Nat) (b : Direct.Instance) (init : Regs) (q : Schedule)
    (input : σ → Prop) : Prop where
  advance : ∀ pc s es ds x t op j u tail rest z,
    Arrived e a c id b init q input pc s es ds x →
    Direct.step b.code pc s = some (t, op) →
    Take c q.effect t op es ds j u tail rest → Lead e id pc 0 x z →
    Stays e a.service z ∧ ∀ y path, Segment e a.service (e.depth z) z y path →
      Checked fixed c k d e a q z y path t u op ∧ a.state z = a.state x ∧
      Pays a db c path ∧ Here e id j 0 y
  close : ∀ pc s x t v root z,
    Arrived e a c id b init q input pc s [] [] x →
    Direct.step b.code pc s = some (t, .done v root) → Lead e id pc 0 x z →
    ReturnsAt e id z ∧ a.validExit z ∧
      a.abi.reg z 0 = some v ∧ a.abi.cell z = some root ∧ a.state z = a.state x

def Local (k : Bytes) (d : Subcall) (e : Engine σ) (a : Adapter σ τ) (db : Direct.Backend τ)
    (id : Nat) (m : Call.Method) (b : Direct.Instance) (init : Regs)
    (q : Schedule) (x : σ) :=
  let entry := fun y => y = x
  let inner := CalledFrom e a id m m.outer entry
  let worker := CalledFrom e a m.outer.target m m.inner inner
  FrameABI e a id m m.outer entry ∧
  FrameABI e a m.outer.target m m.inner inner ∧
  Worker m.fixed k d e a db m.config m.inner.target b init q worker

def Aligned (k : Bytes) (d : Subcall) (e : Engine σ) (id : Nat) (m : Call.Method) (b : Direct.Instance)
    (init : Regs) (db : Direct.Backend τ) (before : τ) (q : Schedule)
    (a : Adapter σ τ) (pages : Memory.Pages) (reply : Handler σ) (input : Query) :=
  match e.boot input with
  | .error _ => False
  | .ok x =>
    a.state x = before ∧ m.outer.owner = account m.config slot ∧
    Memory.inputs input m.fixed = some m.args ∧
    (Memory.root e.program id input input.callerMem).map Memory.encode = some m.before ∧
    Local k d e (Memory.view e id m.config m.fixed
      { a with service := serve e reply } pages input q.requests) db id m b init q x

end Update.Descent
