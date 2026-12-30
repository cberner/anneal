-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CheckedExit
import TableCaller

namespace MVCC.FiniteTable
open PublicMap TableBytes TableCaller Update.Machine
open Direct.Primitive (Returns)
open PageEvents (backend Consistent)
open Trusted.MirSemantics

-- The primitive supply is indexed by reservation number and size.
-- Before running the checker the page service reports just its own
-- ordered deliveries. In particular it has no proposed old value,
-- register observation, final root or branch schedule.
structure Input where
  base : Spec.Store
  before : TableCaller.Snapshot
  supply : Update.Feed.Supply
  key : Blob
  value : Option Blob
  state : Type
  test : EditCheck.Case state
  budget : Nat
  delivered : PageEvents.Version

def Input.log (a : Input) := PageHistory.history a.before.version a.delivered
def Input.db (a : Input) := backend a.base
def Input.id (a : Input) := Update.Table.entry false (a.value.map encode)
def Input.trial (a : Input) : Update.Plan.Trial a.state PageEvents.Version :=
  ⟨a.test, a.db, a.log, a.budget⟩

noncomputable def Input.issue (a : Input) (f : File) :=
  Update.Table.issue false f.format Spec.compareBytes (Spec.byteSeparator none)
    a.db a.before a.supply (encode a.key) (a.value.map encode)

noncomputable def Input.respond (a : Input) (f : File) :=
  Update.Table.respond false f.format Spec.compareBytes (Spec.byteSeparator none)
    a.db a.before a.supply (encode a.key) (a.value.map encode)

noncomputable def Input.validate (a : Input) (f : File) :=
  Update.Table.validates false f.format Direct.Calls.insertBytes Direct.Calls.deleteBytes
    a.before (encode a.key) (a.value.map encode) a.trial

structure Accepted (f : File) (s : Store) (r : Root) (a : Input) : Prop where
  initial : TableCaller.initial a.before = r
  cache : Consistent s (a.db.read a.before.version)
  table : Update.Table.Ready a.db f.format a.before
  space : Update.Table.Space false f.format Spec.compareBytes (Spec.byteSeparator none)
    a.db a.before a.supply (encode a.key) (a.value.map encode)
  installed : Update.Plan.Installed a.id a.test.e
  target : a.test.id = a.id
  width : a.test.fixed = false
  layout : a.test.c = f.format
  check : a.issue f (a.validate f)

noncomputable def Input.edit (a : Input) (q : Schedule) (n : Nat) (out : Out) : TableCaller.Edit :=
  ⟨a.base, a.before, a.supply, a.key, a.value, a.state,
   Update.Table.invocation a.test a.log q, a.test.visible, n, out⟩

def Returned (a : Input) (n : Nat) (out : Out) :=
  Caller.invoke a.test.e a.test.f a.test.q n = some out

-- The transaction uses the result of an actual successful invocation.
-- The raw checker establishes that such an invocation exists and that
-- every budget with a successful return gives the very same output.
def Admitted (f : File) (s : Store) (r : Root) (e : TableCaller.Edit) :=
  ∃ a q n out, Accepted f s r a ∧ Returns (a.respond f) q ∧
    Returned a n out ∧ e = a.edit q n out

structure Refined (f : File) (s : Store) (r : Root) (e : TableCaller.Edit) : Prop where
  cache : Consistent s ((backend e.base).read e.before.version)
  image : Image f s r ((backend e.base).read e.before.version) e.before.height e.before.tree
  invoked : Caller.invoke e.call.e e.call.handler e.call.input e.fuel = some e.out
  agrees : Memory.agrees e.call.pages ((backend e.base).read e.held) e.out = true
  live : Memory.live e.call.pages e.out =
    some (Spec.lookup (encode e.key) (Update.rows e.before.tree))
  result : ∃ next, finish f e = some next ∧ Observed f e next ∧ Rebuilt f e next

def Law :=
  ∀ f s r,
    (∀ a, Accepted f s r a →
      ∃ q out n, Returns (a.respond f) q ∧
        (∀ j, Returned a (n+j) out) ∧ (∀ j v, Returned a j v → v = out) ∧
        a.test.saved out.callerMem = a.delivered.length ∧
        ∀ j, let e := a.edit q (n+j) out
          Admitted f s r e ∧ e.held = a.before.version ++ a.delivered ∧ Refined f s r e) ∧
    ∀ e, Admitted f s r e → Refined f s r e

end MVCC.FiniteTable
