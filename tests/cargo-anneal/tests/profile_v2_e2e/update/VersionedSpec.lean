-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FinisherSpec
import HeaderFrameSpec
import StoreFlowSpec
import WrapperStoreSpec
import DescentWorkerSpec
import ExitSpec

namespace Update.Machine.StoreFlow
open Spec Dispatch TreeFlow Public Caller
variable {σ τ : Type}

-- At return the installed controller supplies the block shape.
structure Rules (e : Engine σ) (a : Adapter σ τ) (c : Config)
    (id : Nat) (b : Direct.Instance) (init : Regs) (q : Schedule)
    (input : σ → Prop) : Prop where
  initial : ∀ x, input x → Initial a.abi x init
  cross : ∀ {pc s es ds x t op j u tail rest z y path},
    Publications.Arrived e a c id b init q input pc s es ds x →
    Direct.step b.code pc s = some (t, op) →
    Take c q.effect t op es ds j u tail rest → Lead e id pc 0 x z →
    Segment e a.service (e.depth z) z y path →
    Cross e a.abi b pc x s y u op

end Update.Machine.StoreFlow

namespace Update.Descent.Versioned
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Public Machine.Caller
open Machine.Payment (History ordered charges)
open Machine.Publications (Arrived Complete writes)
open Physical (Matches)

variable {σ τ : Type}

-- The worker reads the current transaction version from each state.
-- Do not ask the page service for a list of high-level operations.
def Versions (a : Adapter σ τ) (h : History τ) (pos : σ → Nat)
    (path : List (σ × σ)) :=
  ∀ edge, edge ∈ path → a.state edge.1 = h.state (pos edge.1) ∧
    a.state edge.2 = h.state (pos edge.2)

-- A recursive call must justify its own blocks and page actions.
-- A constructor can supply the usual result register or the inputs,
-- span and return copy needed to derive that result. Other transfers
-- require the local ABI as before. Check the physical publications of
-- the single root operation, or none for a passive call. The position
-- and size of the root interval are not supplied.
def Observed (fixed : Bool) (c : Config) (k : Bytes) (d : Subcall)
    (e : Engine σ) (a : Adapter σ τ) (db : Direct.Backend τ)
    (h : History τ) (pos : σ → Nat) (q : Schedule)
    (z y : σ) (path : List (σ × σ)) (t u : Regs) (op : Direct.Transfer)
    (finisher : Option Finisher.Supply := none) :=
  let ordinary := Received e a c q z y path t u op ∧
    path.all (ordered pos) = true ∧ Matches db c h (pos z) (pos y) (q.due op)
  match op with
  | .call id xs dst _ =>
    if recursive id then
      Incoming e a.abi z xs ∧
        Physical.Seen fixed c k d db h pos e a.abi z y path dst
    else if Nat.beq id Site.newRoot then
      Incoming e a.abi z xs ∧
        (Header.observed e a.abi xs dst y path = true ∨ a.abi.reg y dst = u dst) ∧
        path.all (ordered pos) = true ∧ Matches db c h (pos z) (pos y) (q.due op)
    else ordinary
  | .finish xs dst _ =>
    match finisher with
    | none => ordinary
    | some src => Finisher.Seen src fixed c db h pos e a.abi z y path xs dst
  | _ => ordinary

-- For a jump or a successful assertion check only the live switch
-- operand, if any. For a call check the site, and if the callee ran,
-- inspect its return link before the pop. For a drop check the
-- destructor instruction or the service taking its argument.
def Resume (e : Engine σ) (id j : Nat) (z : σ) (t : Regs)
    (path : List (σ × σ)) : Direct.Transfer → Prop
  | .jump _ | .check .. => workerSwitch e z t = true
  | .call _ _ dst _ | .finish _ dst _ => EditCheck.callback e id dst j z path = true
  | .drop .. => EditCheck.release e id j z path = true
  | .done .. => False

structure Worker (fixed : Bool) (k : Bytes) (d : Subcall)
    (e : Engine σ) (a : Adapter σ τ) (db : Direct.Backend τ)
    (h : History τ) (pos : σ → Nat)
    (c : Config) (id : Nat) (b : Direct.Instance) (init : Regs) (q : Schedule)
    (input : σ → Prop) (finisher : Option Finisher.Supply := none) : Prop where
  start : ∀ x, input x → pos x = 0 ∧ a.state x = h.state 0
  -- Stack preservation follows from the installed terminator. Check
  -- the adapter observations on every completed segment. A client can
  -- still identify the successor directly on that segment.
  advance : ∀ pc s es ds x t op j u tail rest z,
    Arrived e a c id b init q input pc s es ds x →
    Direct.step b.code pc s = some (t, op) →
    Take c q.effect t op es ds j u tail rest → Lead e id pc 0 x z →
    ∀ y path, Segment e a.service (e.depth z) z y path →
      Observed fixed c k d e a db h pos q z y path t u op finisher ∧
      pos z = pos x ∧ a.state z = a.state x ∧
      Versions a h pos path ∧ (Resume e id j z t path op ∨ Here e id j 0 y)
  stores : StoreFlow.Rules e a c id b init q input
  -- The installed decoder identifies the return instruction. The
  -- adapter still decides whether this frame is safe to pop.
  exit : ∀ pc s x t v root z,
    Arrived e a c id b init q input pc s [] [] x →
    Direct.step b.code pc s = some (t, .done v root) → Lead e id pc 0 x z →
    a.validExit z

-- Identify the caller's held version even if two private versions
-- expose identical rows. Later calls may add valid publications.
def Returned (db : Direct.Backend τ) (c : Config) (q : Schedule)
    (h : History τ) (held : τ) :=
  Matches db c h 0 q.requests.length q.requests ∧ held = h.state q.requests.length

-- Bind the counter to the public machine states on this invocation.
-- In particular, specialize at the states from ReturnSlot.AtReturn.
def Counted (e : Engine σ) (reply : Handler σ) (query : Query) (out : Out)
    (pos : σ → Nat) (count : Nat) :=
  ∀ x z, e.boot query = .ok x → Past e (serve e reply) x z →
    e.tick z = .done (.returned out) → pos x = 0 ∧ pos z = count

-- Install the accounting function in the proof, not in the observation
-- contract. The handler, query, register layout and caller memory of
-- the invocation are unchanged.
def instrument (a : Adapter σ τ) (q : Schedule) (pos : σ → Nat) :=
  { a with published := charges q pos }

def Local (k : Bytes) (d : Subcall) (e : Engine σ) (a : Adapter σ τ)
    (db : Direct.Backend τ) (h : History τ) (pos : σ → Nat)
    (id : Nat) (m : Call.Method) (b : Direct.Instance) (init : Regs)
    (q : Schedule) (x : σ) (reader : Option (σ → Option Out) := none)
    (finisher : Option Finisher.Supply := none) :=
  let entry := fun y => y = x
  let inner := CalledFrom e a id m m.outer entry
  let worker := CalledFrom e a m.outer.target m m.inner inner
  (match reader with
    | none => WrapperStore.Kept e a id m m.outer entry
    | some raw => WrapperStore.Read e a id m entry raw) ∧
  WrapperStore.Kept e a m.outer.target m m.inner inner ∧
  FrameClock e a id m m.outer (Seen e a id m m.outer entry) pos ∧
  FrameClock e a m.outer.target m m.inner
    (Seen e a m.outer.target m m.inner inner) pos ∧
  Worker m.fixed k d e a db h pos m.config m.inner.target b init q worker finisher

-- The service may have many replies. Check all local rules for
-- this relation before considering any particular return state.
def OnHistory (k : Bytes) (d : Subcall) (e : Engine σ) (id : Nat) (m : Call.Method)
    (b : Direct.Instance) (init : Regs) (db : Direct.Backend τ)
    (h : History τ) (pos : σ → Nat) (before : τ) (q : Schedule)
    (a : Adapter σ τ) (pages : Memory.Pages) (input : Query) (x : σ)
    (reader : Option (σ → Option Out) := none)
    (finisher : Option Finisher.Supply := none) :=
  a.state x = before ∧ m.outer.owner = account m.config slot ∧
  Memory.inputs input m.fixed = some m.args ∧
  (Memory.root e.program id input input.callerMem).map Memory.encode = some m.before ∧
  Local k d e (Memory.view e id m.config m.fixed
    (instrument a q pos) pages input q.requests)
    db h pos id m b init q x reader finisher

def Aligned (k : Bytes) (d : Subcall) (e : Engine σ) (id : Nat) (m : Call.Method)
    (b : Direct.Instance) (init : Regs) (db : Direct.Backend τ)
    (h : History τ) (pos : σ → Nat) (before : τ) (q : Schedule)
    (a : Adapter σ τ) (pages : Memory.Pages) (reply : Handler σ) (input : Query)
    (reader : Option (σ → Option Out) := none)
    (finisher : Option Finisher.Supply := none) :=
  match e.boot input with
  | .error _ => False
  | .ok x => OnHistory k d e id m b init db h pos before q
      { a with service := serve e reply } pages input x reader finisher

end Update.Descent.Versioned
