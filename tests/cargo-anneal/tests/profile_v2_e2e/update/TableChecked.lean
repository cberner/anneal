-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableRunSpec
import PublicationsPrefix
import PlanRun
import TableLoan

namespace Update.Table
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {db : Direct.Backend τ} {s : Snapshot τ} {f : Feed.Supply}
    {k : Bytes} {v : Option Bytes}
    {ins del : Direct.Instance} {q : Schedule} {w : Plan.Work}

-- Intermediate rule shared by the finite checker and the interpreter
-- with a publication contract. They establish the same correspondence
-- between worker transfers and the interpreter.
def AtEntry (fixed : Bool) (c : Config) (ins del : Direct.Instance)
    (db : Direct.Backend τ) (s : Snapshot τ) (k : Bytes) (value : Option Bytes)
    (q : Schedule) (i : ServiceCall σ τ) (x : σ) :=
  match value with
  | some v =>
    Caller.Connected i.e (insertId fixed) (Call.put fixed c s.header k v) ins
      (Grow.initial c (.bytes k) (.bytes v) s.header) db s.version q
      i.adapter i.pages i.input x
  | none =>
    Caller.Connected i.e (removeId fixed) (Call.cut fixed c s.header k) del
      (Driver.initial c k true s.header) db s.version q
      i.adapter i.pages i.input x

def FromEntry (fixed : Bool) (c : Config) (cmp : Compare) (ins del : Direct.Instance)
    (db : Direct.Backend τ) (s : Snapshot τ) (k : Bytes) (v : Option Bytes)
    (q : Schedule) :=
  ∀ (σ : Type) (i : ServiceCall σ τ) x, Plan.Installed (entry fixed v) i.e →
    i.e.initial i.input x → Caller.External i.e i.adapter.service →
    AtEntry fixed c ins del db s k v q i x →
    ∀ out, Machine.Run i.e i.adapter.service (.done (.returned out)) x →
      Outcome fixed c cmp db s k v q i out

theorem fromService (all : Publications.Complete q)
    (call : FromEntry fixed c cmp ins del db s k v q) :
    ByService fixed c cmp ins del db s k v q := by
  intro σ i x engine boot external trace out raw
  have localABI : AtEntry fixed c ins del db s k v q i x := by
    cases v <;> obtain ⟨state, owner, args, root, outer, inner, work⟩ := trace <;>
      exact ⟨state, owner, args, root, outer, inner, Publications.worker all work⟩
  have outcome := call σ i x engine boot external localABI out raw
  exact ⟨outcome, readback outcome.2.1⟩

-- A particular handler is one permitted service relation. Convert
-- its finite execution into a raw run without changing the query,
-- observations, publications or returned memory.
theorem ByService.run (call : ByService fixed c cmp ins del db s k v q) :
    Run fixed c cmp ins del db s k v q := by
  intro σ i engine abi fuel out raw
  unfold Caller.invoke at raw
  cases boot : i.e.boot i.input with
  | error _ => rw [boot] at raw; cases raw
  | ok x =>
    rw [boot] at raw
    have seen : Connected fixed c ins del db s k v q i.serviceCall x := by
      cases v <;> rw [Aligned, Publications.Aligned, boot] at abi <;> exact abi
    exact (call σ i.serviceCall x engine boot (fun _ _ _ _ h => h.2)
      seen out (Caller.sound raw)).1

private theorem observed {a : Plan.Trial σ τ} {m : Call.Method} {id b init}
    (owner : m.outer.owner = account m.config Public.slot)
    (valid : a.Valid m.fixed m.config id) (checked : a.check b m init w = true ∧
      confirms a b m init w = true) :
    let i := invocation a.raw a.history w.q
    Publications.Aligned i.e id m b init a.db a.before w.q i.adapter i.pages i.handler i.input ∧
    ∃ out n, (∀ j, Caller.invoke i.e i.handler i.input (n+j) = some out) ∧
      (∀ j v, Caller.invoke i.e i.handler i.input j = some v → v = out) ∧
      a.raw.saved out.callerMem = a.history.writes.length ∧
      w.q.requests.length = a.history.writes.length ∧
      Memory.agrees a.raw.pages (a.db.read a.held) out = true := by
  obtain ⟨checked, confirmed⟩ := checked
  rw [Plan.Trial.check, Bool.and_eq_true] at checked
  have size : w.q.requests.length = a.history.writes.length := Plan.count checked.1
  have prepared : (a.worker b m w).Prepared m a.db a.history := by
    refine ⟨owner, valid.config.symm, valid.fixedWidth.symm, rfl, valid.service, ?_⟩
    change a.history.accepts a.db a.raw.c w.q = true
    rw [valid.config]
    exact checked.1
  obtain ⟨⟨_, _, aligned⟩, x, out, start, run, saved, report⟩ :=
    EditCheck.Worker.accepted prepared checked.2
  rw [confirms, report] at confirmed
  dsimp only [Plan.Trial.worker, EditCheck.Worker.t] at start run
  obtain ⟨n, works⟩ := Caller.finite run
  refine ⟨?_, out, n, ?_, ?_, saved.trans size, size, confirmed⟩
  · rw [← valid.entry]
    exact Publications.forget aligned
  · intro j
    change Caller.invoke a.raw.e a.raw.f a.raw.q (n+j) = _
    rw [Caller.invoke, start]
    exact works j
  · intro j v got
    change Caller.invoke a.raw.e a.raw.f a.raw.q j = _ at got
    rw [Caller.invoke, start] at got
    obtain ⟨m, later⟩ := Caller.finite (Caller.sound got)
    have same := later n
    rw [Nat.add_comm, works] at same
    exact (Option.some.inj same).symm

theorem fromCheck (issued : Returns (issue fixed c cmp pick db s f k v) w)
    (call : Run fixed c cmp ins del db s k v w.q) :
    Checked fixed c cmp pick ins del db s f k v w.q := by
  intro σ t h fuel a valid first fits
  have checked := (issued _).mp fits
  have raw : Aligned fixed c ins del db s k v w.q (invocation t h w.q) ∧
      ∃ out n, (∀ j, Caller.invoke t.e t.f t.q (n+j) = some out) ∧
        (∀ j v, Caller.invoke t.e t.f t.q j = some v → v = out) ∧
        t.saved out.callerMem = h.writes.length ∧
        w.q.requests.length = h.writes.length ∧
        Memory.agrees t.pages (db.read (h.state h.writes.length)) out = true := by
    cases v with
    | none =>
      rw [Aligned, ← first]
      exact observed (a := a) (m := Call.cut fixed c s.header k) (b := del)
        (init := Driver.initial c k true s.header) rfl valid checked
    | some value =>
      rw [Aligned, ← first]
      exact observed (a := a) (m := Call.put fixed c s.header k value) (b := ins)
        (init := Grow.initial c (.bytes k) (.bytes value) s.header) rfl valid checked
  obtain ⟨abi, out, n, works, only, saved, count, agrees⟩ := raw
  have result := call σ _ valid.engine abi _ out (works 0)
  refine ⟨out, n, works, only, saved, count, agrees, ?_, ⟨w, rfl, issued, checked⟩,
    result⟩
  rw [Memory.fromHandle _ _ _ agrees, ← saved]
  exact result.2.1

end Update.Table
