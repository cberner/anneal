-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableInput
import TableChoice
import PhysicalMiss
import PublicationsClient
import MissClient
import Decode

namespace TableExample
open Trusted.MirSemantics Trusted.Framework Spec Update Update.Machine
open WriterPage (page)
open Direct.Example (Cache backend)
open Hit (engine c held resolve resume tree dir supply)

-- A miss must supply a reusable table even if the allocator is
-- incapable of making any successful reservation.
private theorem noWrites (t : Table.Snapshot Cache)
    (same : t.directory = dir) (version : t.version = held)
    (head : t.root = some (page, 5)) (ok : Table.Ready backend c t) :
    t = start := by
  obtain ⟨x, d, h, view, sum⟩ := t
  cases same
  cases version
  cases view with
  | none => cases head
  | some v =>
    change some (v.root, sum) = some (page, 5) at head
    obtain ⟨root, rfl⟩ := Prod.mk.inj (Option.some.inj head)
    obtain ⟨rfl, rfl⟩ := (Decode.law.2.2 _ _ _ _ Hit.starts.2.1).2 h v
      ok.valid root.symm
    rfl

-- Keep the query abstract while applying the local ABI facts. In
-- particular this use of the theorem supplies no height measurement.
theorem recorded {k : Bytes} {q : Schedule} {a : Adapter State Cache}
    {input : Query} {p : Prop} {n : Nat} {out : Out}
    (rule : Table.Recursive true c compareWords Hit.pick Direct.Calls.insertWord
      Direct.Calls.deleteWord backend start supply k none q)
    (obs : p ∧ Caller.Aligned engine 11 (Call.cut true c Hit.before k) Hit.body
      (TreeFlow.Driver.initial c k true Hit.before) backend held q a resolve resume input)
    (trace : ∀ d, Descent.BoundTo true c compareWords Hit.pick backend start
      supply k none d → Descent.Physical.Law true c k q d →
      Descent.Client.Audit k d engine 11
        (Call.cut true c Hit.before k) Hit.body (TreeFlow.Driver.initial c k true Hit.before)
        q a resolve resume input)
    (ok : Caller.invoke engine resume input n = some out) :
    Table.Result true c compareWords backend start k none q
      ⟨engine, resume, input, a, resolve⟩ out := by
  obtain ⟨d, link, _, law, blocks, call⟩ := rule
  exact call State ⟨engine, resume, input, a, resolve⟩ .ordinary
    (Descent.Client.verified (m := Call.cut true c Hit.before k)
      law (Publications.forget obs.2) (trace d link blocks.2.1)) n out ok

-- Derive the same task from the primitive feed before consulting
-- the record of this invocation. A repair route is impossible here.
private theorem taskOf {d : Descent.Subcall}
    (bound : Descent.BoundTo true c compareWords Hit.pick backend start
      supply Miss.key none d) : d = .miss Miss.leaf := by
  cases d with
  | idle | put => cases bound
  | miss p =>
    have eq : p = Miss.leaf :=
      (bound (fun search => search = Miss.leaf)).mp ⟨⟨rfl, Nat.le_refl 3⟩, rfl⟩
    rw [eq]
  | cut =>
    obtain ⟨_, _, _, _, _, remove, _⟩ := bound
    refine False.elim (Table.exclusive (no := fun _ => True) ?_
      (Table.succeeded remove))
    exact ⟨⟨rfl, Nat.le_refl 3⟩, trivial⟩

private theorem checked {d} (h : Descent.BoundTo true c compareWords Hit.pick
    backend start supply Miss.key none d)
    (law : Descent.Physical.Law true c Miss.key Miss.schedule d) :
    Descent.Client.Audit Miss.key d engine 11 Miss.method Hit.body Miss.init
      Miss.schedule Miss.adapter resolve resume Miss.input := by
  cases taskOf h
  exact Miss.byHistory law

-- Derive the state used by the next public call from the raw
-- publication counter and both helper returns.
private theorem returned {a : Adapter State Cache} {input : Query}
    {n : Nat} {out : Out}
    (rule : Table.Recursive true c compareWords Hit.pick Direct.Calls.insertWord
      Direct.Calls.deleteWord backend start supply Miss.key none Miss.schedule)
    (physical : (Hit.history held).Valid backend ∧
      Descent.Versioned.Aligned Miss.key (.miss Miss.leaf) engine 11 Miss.method
        Hit.body Miss.init backend (Hit.history held) Miss.test.visible held
        Miss.schedule a resolve resume input)
    (ok : Caller.invoke engine resume input n = some out) :
    Descent.Versioned.Returned backend c Miss.schedule (Hit.history held)
      (a.held out.callerMem) ∧
    Descent.Versioned.Counted engine resume input out Miss.test.visible 0 := by
  obtain ⟨d, link, _, _, ⟨_, _, answer, _⟩, _⟩ := rule
  cases taskOf link
  let i : Table.Invocation State Cache := ⟨engine, resume, input, a, resolve⟩
  have fact : Table.FromVersions (.miss Miss.leaf) true c Direct.Calls.insertWord
      Direct.Calls.deleteWord backend start Miss.key none Miss.schedule i
      (Hit.history held) Miss.test.visible := physical.2
  exact (answer State i _ _ .ordinary physical.1 fact n out ok).2

-- A fresh call can read the old header and page image through the
-- returned table. Keep both equalities across the client boundary.
def First (out : Out) (t : Table.Snapshot Cache) :=
  Caller.invoke engine resume Miss.input 3600 = some out ∧
    Memory.owed resolve out = some none ∧
    first.adapter.held out.callerMem = t.version ∧
    Memory.root engine.program 11 Miss.input out.callerMem =
      some (Plan.Trial.headerAt t.root (Update.rows t.tree).length) ∧
    t = start ∧ Table.Ready backend c t

theorem miss (law : Table.Law) : ∃ out t, First out t := by
  have gone := Miss.fromService.1
  have size : Table.Space true c compareWords Hit.pick backend start supply
      Miss.key none := ⟨fun _ => rfl, fun ne => False.elim (ne gone)⟩
  obtain ⟨q, ret, _, _, run⟩ := law.1 Hit.base _ backend
    (Direct.Example.Pages.validBackend true) start supply Miss.key none ready size
  have eq : q = Miss.schedule := (ret (· = Miss.schedule)).mp
    (Or.inl ⟨⟨rfl, Nat.le_refl 3⟩, rfl⟩)
  subst q
  obtain ⟨_, facts, _, ⟨out, actual⟩, see⟩ := Miss.exercise
  obtain ⟨raw, _, _, _, _, clear, same, _, _, _⟩ := see out actual
  obtain ⟨_, _, root, n, owed, head, _, _, due, _, next⟩ :=
    recorded run facts (fun _ => checked) raw.2.2.1
  cases Option.some.inj (due.symm.trans clear)
  have here : root = some (page, 5) := by
    have fields : Plan.Trial.headerAt root n = some ⟨page, 5, 3⟩ :=
      Option.some.inj (head.symm.trans same)
    cases root with
    | none => cases fields
    | some x =>
      cases x
      cases fields
      rfl
  obtain ⟨pending, t, empty, _, store, atCall, atRoot, valid, countRows, _⟩ :=
    next (first.adapter.held out.callerMem) rfl
  change pending = [] at empty
  subst pending
  have call : first.adapter.held out.callerMem = held :=
    (returned (input := Miss.input) (a := Miss.adapter) run Miss.recorded raw.2.2.1).1.2
  refine ⟨out, t, raw.2.2.1, clear, atCall.symm, ?_,
    noWrites t store (atCall.trans call) (atRoot.trans here) valid, valid⟩
  rw [atRoot, countRows]
  exact head

end TableExample
