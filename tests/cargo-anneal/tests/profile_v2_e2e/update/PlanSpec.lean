-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditCheckSpec
import ForwardMapSpec

namespace Update.Plan
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine EditCheck

-- Only the two installed interpreters for this entry. In particular
-- a user-supplied transition function cannot satisfy this predicate.
inductive Installed (id : Nat) : {σ : Type} → Engine σ → Prop where
  | ordinary : Installed id (sequential id)
  | tagged : Installed id (borrows id)

-- Raw call, ABI observations, service and transaction stream. No
-- proposed path, register file, callback result or edit is stored here.
structure Trial (σ τ : Type) where
  raw : Case σ
  db : Direct.Backend τ
  history : Payment.History τ
  fuel : Nat

structure Work where
  q : Schedule
  edit : Option RootEdit

namespace Trial

variable {σ τ : Type} (a : Trial σ τ)

def before := a.history.state 0
def held := a.history.state a.history.writes.length
def initial := a.db.read a.before

structure Valid (fixed : Bool) (c : Config) (id : Nat) : Prop where
  engine : Installed id a.raw.e
  entry : a.raw.id = id
  fixedWidth : a.raw.fixed = fixed
  config : a.raw.c = c
  service : a.history.Valid a.db

def worker (b : Direct.Instance) (m : Call.Method) (w : Work) : Worker σ :=
  ⟨a.raw, m.inner.target, b, w.q, a.fuel, w.edit⟩

noncomputable def check (b : Direct.Instance) (m : Call.Method) (init : Regs)
    (w : Work) :=
  a.history.accepts a.db m.config w.q && (a.worker b m w).check m init

noncomputable def adding (fixed : Bool) (c : Config) (b : Direct.Instance)
    (first : Data) (k v : Bytes) :=
  a.check b (Call.put fixed c first k v)
    (Grow.initial c (.bytes k) (.bytes v) first)

noncomputable def cutting (fixed : Bool) (c : Config) (b : Direct.Instance)
    (first : Data) (k : Bytes) :=
  a.check b (Call.cut fixed c first k) (Driver.initial c k true first)

-- Observe the version of the last actual publication, including the
-- case of an empty history. The output comes from the invocation.
def Ran (c : Config) (w : Work) (post : Out → Prop) :=
  ∃ out n, (∀ k, Caller.invoke a.raw.e a.raw.f a.raw.q (n + k) = some out) ∧
    (∀ k v, Caller.invoke a.raw.e a.raw.f a.raw.q k = some v → v = out) ∧
    a.raw.saved out.callerMem = a.history.writes.length ∧
    w.q.requests.length = a.history.writes.length ∧
    Direct.Run a.db c a.before w.q.requests a.held ∧ post out

def headerAt (root : Option Child) (count : Nat) : Option Memory.Root :=
  root.map fun child => ⟨child.1, child.2, count⟩

-- Read the actual guard, root and any pending deletion. A bad
-- encoding gives none instead of some none and is rejected.
def Seen (old : Option Bytes) (root : Option Child) (count : Nat)
    (owed : Option Memory.Removal) (out : Out) :=
  Memory.value a.raw.pages (a.db.read a.held) out = some old ∧
    Memory.root a.raw.e.program a.raw.id a.raw.q out.callerMem =
      some (headerAt root count) ∧
    (Memory.root a.raw.e.program a.raw.id a.raw.q out.callerMem).map Memory.size =
      some count ∧
    Memory.owed a.raw.pages out = some owed

end Trial
end Update.Plan
