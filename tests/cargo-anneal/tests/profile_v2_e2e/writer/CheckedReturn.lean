-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EmptyCase

namespace CheckedCalls
open Trusted.MirSemantics Trusted.Framework Spec Dispatch TreeFlow Update Update.Machine
open Direct.Example (Cache backend)
variable {σ : Type}

-- Exercise the implication from a finite check alone. In particular,
-- there are no local ABI facts or proposed caller outputs here.
def Covers {σ : Type} (fixed : Bool) (c : Config) (cmp : Compare)
    (s : Table.Snapshot Cache) (k : Bytes) (v : Option Bytes) (q : Schedule)
    (t : EditCheck.Case σ) (h : Payment.History Cache) (f : Feed.Supply) (fuel : Nat) :=
  let a := Plan.Trial.mk t backend h fuel
  let pick := if fixed then (fun x _ => x) else byteSeparator none
  let ins := if fixed then Direct.Calls.insertWord else Direct.Calls.insertBytes
  let del := if fixed then Direct.Calls.deleteWord else Direct.Calls.deleteBytes
  ∃ out n, (∀ j, Caller.invoke t.e t.f t.q (n+j) = some out) ∧
    (∀ j x, Caller.invoke t.e t.f t.q j = some x → x = out) ∧
    t.saved out.callerMem = h.writes.length ∧ q.requests.length = h.writes.length ∧
    Memory.agrees t.pages (backend.read (h.state h.writes.length)) out = true ∧
    Memory.live t.pages out = some (lookup k (rows s.tree)) ∧
    (∃ w : Plan.Work, w.q = q ∧
      Direct.Primitive.Returns (Table.issue fixed c cmp pick backend s f k v) w ∧
      Table.validates fixed c ins del s k v a w) ∧
    Table.Result fixed c cmp backend s k v q (Table.invocation t h q) out

def Clear (t : EditCheck.Case σ) :=
  ∃ n out, Caller.invoke t.e t.f t.q n = some out ∧ Memory.owed t.pages out = some none

-- Connect the decoded release to the very same return of the
-- checker. A service cannot supply a separate result for this test.
private theorem confirmed {a : Plan.Trial σ Cache} {m : Call.Method} {id b init w}
    (owner : m.outer.owner = account m.config Public.slot)
    (valid : a.Valid m.fixed m.config id)
    (run : a.check b m init w = true) (clear : Clear a.raw) :
    Table.confirms a b m init w = true := by
  rw [Plan.Trial.check, Bool.and_eq_true] at run
  have prepared : (a.worker b m w).Prepared m a.db a.history := by
    refine ⟨owner, valid.config.symm, valid.fixedWidth.symm, rfl, valid.service, ?_⟩
    change a.history.accepts a.db a.raw.c w.q = true
    rw [valid.config]
    exact run.1
  obtain ⟨_, x, out, start, steps, _, report⟩ :=
    EditCheck.Worker.accepted prepared run.2
  rw [Table.confirms, report]
  dsimp only [Plan.Trial.worker, EditCheck.Worker.t] at start steps
  obtain ⟨n, other, ran, closed⟩ := clear
  rw [Caller.invoke, start] at ran
  obtain ⟨i, works⟩ := Caller.finite steps
  obtain ⟨j, later⟩ := Caller.finite (Caller.sound ran)
  have same := later i
  rw [Nat.add_comm, works] at same
  cases Option.some.inj same
  exact Table.available _ closed

def choose (fixed : Bool) : Separator :=
  if fixed then (fun a _ => a) else byteSeparator none

noncomputable def insert (fixed : Bool) :=
  if fixed then Direct.Calls.insertWord else Direct.Calls.insertBytes

noncomputable def remove (fixed : Bool) :=
  if fixed then Direct.Calls.deleteWord else Direct.Calls.deleteBytes

noncomputable def passes (a : Plan.Trial σ Cache) (fixed : Bool) (c : Config)
    (s : Table.Snapshot Cache) (k : Bytes) (v : Option Bytes) (w : Plan.Work) :=
  match v with
  | none => a.cutting fixed c (remove fixed) s.header k w
  | some val => a.adding fixed c (insert fixed) s.header k val w

theorem covered {fixed : Bool} {c : Config} {cmp : Compare}
    {s : Table.Snapshot Cache} {k : Bytes} {v : Option Bytes}
    {t : EditCheck.Case σ} {h : Payment.History Cache} {f : Feed.Supply} {fuel : Nat}
    (w : Plan.Work)
    (law : Table.Edits fixed c cmp (choose fixed) (insert fixed) (remove fixed))
    (db : backend.Contract c) (ready : Table.Ready backend c s)
    (room : Table.Space fixed c cmp (choose fixed) backend s f k v)
    (issued : ∀ post, post w → Table.issue fixed c cmp (choose fixed) backend s f k v post)
    (valid : (Plan.Trial.mk t backend h fuel).Valid fixed c (Table.entry fixed v))
    (start : h.state 0 = s.version)
    (ok : passes ⟨t, backend, h, fuel⟩ fixed c s k v w = true) (clear : Clear t) :
    Covers fixed c cmp s k v w.q t h f fuel := by
  obtain ⟨q, responds, _, ⟨_, finite⟩, _⟩ := law _ backend db s f k v ready room
  have eq : q = w.q := (responds (· = w.q)).mp (issued _ rfl)
  subst q
  refine finite σ t h fuel valid start (issued _ ?_)
  cases v with
  | none => exact ⟨ok, confirmed (a := ⟨t, backend, h, fuel⟩)
      (m := Call.cut fixed c s.header k) rfl valid ok clear⟩
  | some val => exact ⟨ok, confirmed (a := ⟨t, backend, h, fuel⟩)
      (m := Call.put fixed c s.header k val) rfl valid ok clear⟩

end CheckedCalls
