-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import StoreCheckSpec

namespace EditCheck.Worker
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine

variable {σ τ : Type}

def complete (es : List Event) (ds : List Data) (i n : Nat) :=
  es.isEmpty && ds.isEmpty && Nat.beq i n

-- Every source of an actual transition is nonterminal. Read its
-- private version once. Only the final state needs a return check.
def ascending (pos : σ → Nat) (last : Nat) :
    Nat → List (σ × σ) → Bool
  | prev, [] => decide (prev ≤ last)
  | prev, (x, _) :: ps =>
    let i := pos x
    decide (prev ≤ i) && ascending pos last i ps

noncomputable def accounts (w : Worker σ) (op : Direct.Transfer)
    (x z y : σ) (path : List (σ × σ)) :=
  Nat.beq (w.t.visible z) (w.t.visible x) &&
    ascending w.t.posted (w.t.visible y) 0 path &&
    Payment.timed w.q op (w.t.visible z) (w.t.visible y)

-- Return at a valid exit without checking the worker's projected
-- result or root here. Their observations follow from earlier reads.
noncomputable def leave (w : Worker σ) (z : σ) (v root : Data) :=
  if returnedAt w.t.e w.id z && w.t.mayExit z then
    some (Reply.mk z v root)
  else none

-- Check the controller from block zero. On exit it must have
-- consumed all events and destructor calls, and every publication.
noncomputable def walk (w : Worker σ) : Nat → AtBlock σ → Option (Reply σ)
  | 0, _ => none
  | n + 1, a =>
    match lead w.t.e w.id a.pc 80 0 a.state, Direct.step w.b.code a.pc a.regs with
    | some z, some (t, op) =>
      match w.transfer z t a.events a.drops op with
      | some (b, path) =>
        if w.accounts op a.state z b.state path && w.links a b op then
          w.walk n b
        else none
      | none =>
        match op with
        | .done v root =>
          if complete a.events a.drops (w.t.visible a.state) w.q.requests.length &&
              w.emptyExit a then
            w.leave z v root
          else none
        | _ => none
    | _, _ => none

variable (w : Worker σ) (m : Call.Method) (init : Regs)
    (db : Direct.Backend τ) (h : Payment.History τ)

noncomputable def stage (id : Nat) (l : Call.Layer)
    (nested : σ → Option (Reply σ)) :=
  wrap w.t id m l nested 24 0 (Public.frame l.owner m.before m.args) true

noncomputable def visit :=
  w.stage m w.t.id m.outer (w.stage m m.outer.target m.inner fun x =>
    if Nat.beq (w.t.visible x) 0 then
      w.walk w.fuel ⟨0, init, w.q.events, w.q.drops, x⟩
    else none)

noncomputable def returned (x : σ) :=
  match w.visit m init x with
  | some r =>
    match w.t.e.tick r.exit with
    | .done (.returned out) => Nat.beq (w.t.saved out.callerMem) w.q.requests.length
    | _ => false
  | none => false

-- Expose the result from the same terminal step for the page service
-- check. There is no independent result supplied with the history.
noncomputable def report : Option Out :=
  match w.t.e.boot w.t.q with
  | .ok x =>
    match w.visit m init x with
    | some r =>
      match w.t.e.tick r.exit with
      | .done (.returned out) => some out
      | _ => none
    | none => none
  | _ => none

-- Decode the inputs and starting header from the query. A successful
-- check follows the raw engine and its designated service handler
-- through both wrappers. The caller supplies no expected return.
noncomputable def check : Bool :=
  match w.t.e.boot w.t.q, Memory.inputs w.t.q m.fixed with
  | .ok x, some vs =>
    Nat.beq (w.t.e.depth x) 1 && atStart w.t.e w.t.id x &&
      compare vs m.args &&
      matchesData ((Memory.root w.t.e.program w.t.id w.t.q w.t.q.callerMem).map
        Memory.encode) m.before && Nat.beq (w.t.posted x) 0 && w.returned m init x
  | _, _ => false

-- The page service supplies a history of its own publications, independent
-- of the model. Recompute the bytes before using it in the proof.
structure Prepared : Prop where
  owner : m.outer.owner = account m.config Public.slot
  config : m.config = w.t.c
  fixed : m.fixed = w.t.fixed
  target : m.inner.target = w.id
  physical : h.Valid db
  checked : h.accepts db w.t.c w.q = true

noncomputable def adapter :=
  w.t.accountWith h.state (Payment.charges w.q w.t.visible)

def Ready :=
  ∃ x, Memory.Start w.t.e w.t.id m w.b init db (h.state 0) w.q
    (w.adapter h) w.t.pages w.t.q x ∧
    Caller.Aligned w.t.e w.t.id m w.b init db (h.state 0) w.q
      (w.adapter h) w.t.pages w.t.f w.t.q

def Achieves :=
  ∀ post, Caller.Certified w.t.e w.t.id m w.b init db (h.state 0) w.q post →
    ∃ out n, (∀ k, Caller.invoke w.t.e w.t.f w.t.q (n + k) = some out) ∧
      (∀ k v, Caller.invoke w.t.e w.t.f w.t.q k = some v → v = out) ∧
      w.t.saved out.callerMem = w.q.requests.length ∧
      let held := h.state w.q.requests.length
      Direct.Run db m.config (h.state 0) w.q.requests held ∧
      post held (Memory.result w.t.pages w.t.e.program w.t.id w.t.q out) ∧
      Memory.Observes w.t.e.program w.t.id m.fixed w.t.pages w.t.q (db.read held) out

def Law :=
  Payment.Law ∧
  ∀ (σ τ : Type) (w : Worker σ) m init (db : Direct.Backend τ) h,
    w.Prepared m db h → w.check m init = true →
    w.Ready m init db h ∧ w.Achieves m init db h

end EditCheck.Worker
