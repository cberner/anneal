-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiReadSpec
import ScanSpec

namespace TableApi
open Spec Dispatch Point

-- Token 2 is the live iterator whose evolving state is threaded through
-- PublicSteps. The two outer handles own the same transaction; only the
-- owned iterator can transfer that ownership to returned guards.
def handle := Data.token 2
def borrowed := Data.fields [handle, transaction, unit]
def owned := Data.fields [borrowed, transaction]

def forward : Scan.Side → Service
  | .front => .front
  | .back => .back

def step (d : Scan.Side) (raw : Data) (more : List Event)
    (ordinary lasting : Data) (leases : List Event) :=
  let es := ⟨forward d, [handle], raw⟩ :: more
  let next := match d with
    | .front => Method.borrowedNext
    | .back => Method.borrowedNextBack
  let keep := match d with
    | .front => Method.ownedNext
    | .back => Method.ownedNextBack
  Run next [borrowed] es ordinary ∧ Run keep [owned] (es ++ leases) lasting

def rangeError (d : Scan.Side) (e : Data) :=
  let failed := present (err e)
  step d failed [] failed failed []

def Loan (fixed : Bool) (r : Snapshot) (lo hi : Nat) (v : Bytes) :=
  let g := guardAt r lo hi
  Dispatch.Trace (withPage fixed) [r.handle, .range lo hi] [] g.repr ∧
  Delivers fixed g v ∧
  ∀ tb b, Held r b → ∀ out, TableRead.Owned.Read (TableRead.program tb)
    fixed g b (TableRead.Owned.wrap g transaction) out ↔ out = asValue fixed v

def item (d : Scan.Side) (g : Scan.Guard) (page : Bytes) :=
  let r : Snapshot := ⟨g.page, page⟩
  let k := guardAt r g.keyLo g.keyHi
  let v := guardAt r g.valueLo g.valueHi
  step d (present (ok (Scan.Read.receiver g page)))
    [⟨.clonePage, [r.handle], r.handle⟩,
     ⟨.guard, [r.handle, .range g.keyLo g.keyHi], k.repr⟩,
     ⟨.guard, [r.handle, .range g.valueLo g.valueHi], v.repr⟩]
    (present (ok (.fields [k.repr, v.repr])))
    (present (ok (.fields [TableRead.Owned.wrap k transaction,
      TableRead.Owned.wrap v transaction]))) [retain, retain]

-- One finite call for every request, not just the successful prefix.
-- Bind the public wrapper to the actual inner guard, error or exhaustion
-- and continue on the returned iterator, including a latched I/O error.
inductive PublicSteps (fixed : Bool) (w : Scan.World) :
    Scan.Data → Scan.History → List Scan.Side → List Scan.Reply → Prop where
  | stop {v log} : PublicSteps fixed w v log [] []
  | done {v d past done u ds rs}
      (call : Scan.Driver w d v (.live past) (.live done) Scan.absent u)
      (outer : step d absent [] absent absent [])
      (rest : PublicSteps fixed w u (.live done) ds rs) :
      PublicSteps fixed w v (.live past) (d :: ds) (.done :: rs)
  | row {v d past done u ds rs g e page}
      (call : Scan.Driver w d v (.live past) (.live done) (Scan.returnedItem g) u)
      (stored : w.store g.page = some page) (outer : item d g page)
      (key : Loan fixed ⟨g.page, page⟩ g.keyLo g.keyHi (e : Entry).1)
      (value : Loan fixed ⟨g.page, page⟩ g.valueLo g.valueHi e.2)
      (rest : PublicSteps fixed w u (.live done) ds rs) :
      PublicSteps fixed w v (.live past) (d :: ds) (.item e :: rs)
  | fail {v d past done p u ds rs}
      (refused : w.allow done p = false)
      (call : Scan.Driver w d v (.live past) (.failed done p) (Scan.returnedError p) u)
      (outer : ∀ e, rangeError d e)
      (rest : PublicSteps fixed w u (.failed done p) ds rs) :
      PublicSteps fixed w v (.live past) (d :: ds) (.error p :: rs)
  | latched {v d past p u ds rs}
      (call : Scan.Driver w d v (.failed past p) (.failed past p) Scan.latched u)
      (outer : rangeError d (.tagged 4 []))
      (rest : PublicSteps fixed w u (.failed past p) ds rs) :
      PublicSteps fixed w v (.failed past p) (d :: ds) (.previousIo :: rs)

def RangeLaw := ∀ fixed c cmp, Types fixed c → KeyOrder c cmp →
  ∀ s allow h root,
    let w : Scan.World := ⟨c, s, cmp, Scan.probes fixed c cmp, allow⟩
    Scan.Snapshot w h root → ∀ a b, Scan.Legal c a → Scan.Legal c b →
      ∀ ds, ∃ v rs, Scan.Starts w root a b v ∧ PublicSteps fixed w v (.live []) ds rs ∧
        Scan.Answers (Scan.selectedRows cmp a b root) ds rs ∧
        (Scan.Reliable w → rs = Scan.normal (Scan.selectedRows cmp a b root) ds)

end TableApi
