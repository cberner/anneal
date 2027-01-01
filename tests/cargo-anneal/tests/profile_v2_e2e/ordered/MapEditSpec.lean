-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableRunSpec
import TableReadSpec

namespace Ordered.Edit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow PageLog Update Update.Machine Update.Table

variable {σ τ : Type}

-- Conservation is about the complete sequences, including the rows of
-- siblings that moved between pages. The same two lists surround the
-- edited slot before and after the call. A miss removes no row.
def Conserved (c : Config) (k : Bytes) (old value : Option Bytes)
    (xs ys : List Entry) :=
  ∃ left right,
    xs = left ++ changeValue k old right ∧
    ys = left ++ changeValue k value right ∧
    (∀ e, e ∈ left → c.lt e.1 k) ∧
    (∀ e, e ∈ right → c.lt k e.1)

-- Open the temporary reader with the header in the caller's memory.
-- On a live tree the cache comes from the released store. Check both
-- the mutable length call (including cleanup) and the results available
-- through a read-only handle on the same tree in each capture.
def Length (fixed : Bool) (c : Config) (db : Store) (h : Option Memory.Root)
    (xs : List Entry) :=
  let slot := Memory.encode h
  ∃ cached,
    (match h with
    | none => cached = absent ∧
      Readback.Open fixed c slot [] (success (readTable cached slot)) ∧
      Readback.Dropped fixed slot cached []
    | some r => ∃ image, db r.page = some image ∧
      let p : Point.Snapshot := ⟨r.page, image⟩
      cached = present p.handle ∧
      Readback.Open fixed c slot [Readback.resolve r.page (success p.handle)]
        (success (readTable cached slot)) ∧
      Readback.Dropped fixed slot cached [.call 14 [p.handle] unit]) ∧
    Readback.Size fixed c slot cached xs.length ∧
    ∀ tb name, TableRead.Metadata (TableRead.program tb) fixed
      (TableRead.table name (readTable cached slot)) xs

-- Fix the release *before* choosing a view. A client can use any M2
-- decoding at the returned root, even if the height was unknown.
structure Published (fixed : Bool) (c : Config) (cmp : Compare)
    (db : Direct.Backend τ) (s : Snapshot τ) (k : Bytes) (value : Option Bytes)
    (h : Option Memory.Root) (t : Snapshot τ) : Prop where
  ready : Ready db c t
  header : h = Plan.Trial.headerAt t.root (rows t.tree).length
  count : Memory.size h = (rows t.tree).length
  unique : ∀ level tree, Update.Valid c (db.read t.version) level tree →
    tree.map View.root = h.map Memory.Root.page → level = t.height ∧ tree = t.tree
  change : Change c cmp (db.read s.version) s.height s.tree k value
    (lookup k (rows s.tree)) (db.read t.version) t.height t.tree
  conserve : Conserved c k (lookup k (rows s.tree)) value (rows s.tree) (rows t.tree)
  len : Length fixed c (db.read t.version) h (rows t.tree)
  reopen : Readback.Reads fixed c cmp (db.read t.version) t.tree

-- Neither caller nor storage service picks the path, the old value,
-- the new root, the published directory or the erase left to drop.
def Result (fixed : Bool) (c : Config) (cmp : Compare)
    (db : Direct.Backend τ) (s : Snapshot τ) (k : Bytes) (value : Option Bytes)
    (q : Schedule) (i : ServiceCall σ τ) (out : Out) :=
  let held := i.adapter.held out.callerMem
  let old := lookup k (rows s.tree)
  Memory.live i.pages out = some old ∧
  ∃ h due,
    Memory.root i.e.program (entry fixed value) i.input out.callerMem = some h ∧
    Memory.size h + old.toList.length = (rows s.tree).length + value.toList.length ∧
    Memory.owed i.pages out = some due ∧
    Direct.Run db c s.version q.requests held ∧
    GuardDrop fixed c db held k old i.pages out due ∧
    (∃ after, Release db c held due after) ∧
    ∀ after, Release db c held due after →
      ∃ pending, ∃ t : Snapshot τ, Deferred k old due pending ∧
        Direct.Run db c held pending after ∧ t.version = after ∧
        t.directory = final s.directory (q.requests ++ pending) ∧
        Published fixed c cmp db s k value h t

-- The page store resolves a writable token carried by this return in
-- the private version held at that instant. It supplies neither a value
-- span nor a row. Immutable and owned guards need no such condition.
def Leased (a : Memory.Pages) (store : Store) (out : Out) :=
  ∀ token lo n drop p bs,
    out.ret = .adtVal 0 (.tuple [.adtVal 1 (.tuple [
      .tuple [.adtVal 1 (.tuple [.bytes token]), lo, n, drop, .unit]])]) →
    a.writable out.callerMem token = some (p, bs) → store p = some bs

-- A history may include later calls. Recover exactly the prefix of
-- complete images and retirements caused by this invocation.
def through (h : Payment.History τ) (n : Nat) : Payment.History τ :=
  { h with writes := h.writes.take n }

-- No execution budget or whole-call check. Read the terminal state
-- through the installed interpreter. The local rules are those of the
-- recursive descent, applied to the raw relation before choosing a
-- return. They inspect the physical writes at each helper frame.
def Native (fixed : Bool) (c : Config) (cmp : Compare)
    (ins del : Direct.Instance) (db : Direct.Backend τ) (s : Snapshot τ)
    (k : Bytes) (value : Option Bytes) (q : Schedule) (task : Descent.Subcall) :=
  ∀ (σ : Type) (i : ServiceCall σ τ) x (h : Payment.History τ) pos,
    Plan.Installed (entry fixed value) i.e → i.e.initial i.input x →
    Caller.External i.e i.adapter.service → h.Valid db →
    FromHistory task fixed c ins del db s k value q i x h pos →
    ∀ out, Machine.Run i.e i.adapter.service (.done (.returned out)) x →
      Leased i.pages (db.read (i.adapter.held out.callerMem)) out →
      ∃ z, Caller.Past i.e i.adapter.service x z ∧
        i.e.tick z = .done (.returned out) ∧
        pos x = 0 ∧ pos z = q.requests.length ∧ pos z ≤ h.writes.length ∧
        (through h (pos z)).accepts db c q = true ∧
        i.adapter.held out.callerMem = h.state (pos z) ∧
        Result fixed c cmp db s k value q i out

-- Availability concerns one step at a time. A stuck instruction,
-- a refused external operation or an unhandled fault violates it.
-- An infinite sequence of machine steps can still satisfy it.
def Enabled (e : Engine σ) (h : Service σ) (x : σ) :=
  ∀ y, Caller.Past e h x y →
    (∀ out, e.tick y ≠ .done (.returned out)) → ∃ z, Next e h y z

-- Follow just the steps strictly below a given call site on the
-- stack. The edge back to the caller ends the obligation. No bound
-- on the number of controller steps or result value is supplied.
def Below (e : Engine σ) (h : Service σ) (z : σ) :=
  Acc (fun v u => Next e h u v ∧ e.depth z < e.depth v) z

-- The calls forwarding the edit to the next wrapper and then to the
-- worker are excluded. Only other calls, such as key encoding and
-- cleanup, must finish. Their arguments and replies are unrestricted
-- here. The local ABI rules govern those separately.
def Passive (e : Engine σ) (h : Service σ) (x : σ) (id : Nat) (l : Call.Layer) :=
  ∀ pc s t name args dst j y z,
    Dispatch.step l.body pc s = some (t, .invoke name args dst j) →
    name ≠ l.target → Lead e id pc 0 y z → Caller.Past e h x z → Below e h z

noncomputable def method (fixed : Bool) (c : Config) (s : Snapshot τ)
    (k : Bytes) : Option Bytes → Call.Method
  | none => Call.cut fixed c s.header k
  | some v => Call.put fixed c s.header k v

-- The worker can call recursive helpers. Their excursions below
-- the worker must finish, including any further nested calls.
def Available (fixed : Bool) (c : Config) (s : Snapshot τ)
    (k : Bytes) (value : Option Bytes) (i : Invocation σ τ) (x : σ) :=
  let m := method fixed c s k value
  let h := Caller.serve i.e i.handler
  Enabled i.e h x ∧
    Passive i.e h x (entry fixed value) m.outer ∧
    Passive i.e h x m.outer.target m.inner ∧
    ∀ pc y z, Lead i.e m.inner.target pc 0 y z → Caller.Past i.e h x z →
      Below i.e h z

-- For a fixed handler the local progress conditions characterize a
-- successful public call, without a whole-call checker or a budget.
-- Derive the actual return, including its publication prefix, before
-- asking whether a pending guard has a live lease.
def Completes (fixed : Bool) (c : Config) (cmp : Compare)
    (ins del : Direct.Instance) (db : Direct.Backend τ) (s : Snapshot τ)
    (k : Bytes) (value : Option Bytes) (q : Schedule) (task : Descent.Subcall) :=
  ∀ (σ : Type) (i : Invocation σ τ) x (h : Payment.History τ) pos,
    Plan.Installed (entry fixed value) i.e → i.e.initial i.input x →
    h.Valid db → FromHistory task fixed c ins del db s k value q i.serviceCall x h pos →
    (Available fixed c s k value i x ↔
      ∃ out n, (∀ j, Caller.invoke i.e i.handler i.input (n + j) = some out) ∧
        (∀ j v, Caller.invoke i.e i.handler i.input j = some v → v = out) ∧
        (through h q.requests.length).accepts db c q = true ∧
        i.adapter.held out.callerMem = h.state q.requests.length ∧
        (Leased i.pages (db.read (i.adapter.held out.callerMem)) out →
          Result fixed c cmp db s k value q i.serviceCall out))

-- The finite route obtains the ABI from the actual machine states.
-- Clients can supply any successful invocation, including a different
-- fuel budget from the one used to check the primitive operation.
def Checked (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) (db : Direct.Backend τ) (s : Snapshot τ)
    (f : Feed.Supply) (k : Bytes) (value : Option Bytes) (q : Schedule) :=
  ∀ (σ : Type) (t : EditCheck.Case σ) (h : Payment.History τ) budget,
    let a : Plan.Trial σ τ := ⟨t, db, h, budget⟩
    a.Valid fixed c (entry fixed value) → h.state 0 = s.version →
    issue fixed c cmp pick db s f k value (validates fixed c ins del s k value a) →
    (∃ x, t.e.initial t.q x ∧ Available fixed c s k value (invocation t h q) x) ∧
      (∃ n out, Caller.invoke t.e t.f t.q n = some out) ∧
      ∀ n out, Caller.invoke t.e t.f t.q n = some out →
        t.saved out.callerMem = h.writes.length ∧
        Result fixed c cmp db s k value q (invocation t h q).serviceCall out

def Edits (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) :=
  ∀ (τ : Type) (db : Direct.Backend τ), db.Contract c →
    ∀ (s : Snapshot τ) (f : Feed.Supply) k value, Ready db c s →
      Space fixed c cmp pick db s f k value →
      ∃ q task,
        Direct.Primitive.Returns (respond fixed c cmp pick db s f k value) q ∧
        Descent.BoundTo fixed c cmp pick db s f k value task ∧
        Descent.Explains fixed c k q task ∧
        Native fixed c cmp ins del db s k value q task ∧
        Completes fixed c cmp ins del db s k value q task ∧
        Checked fixed c cmp pick ins del db s f k value q

def Law :=
  (∀ c, Edits true (Direct.words c) compareWords (fun a _ => a)
    Direct.Calls.insertWord Direct.Calls.deleteWord) ∧
  ∀ c, Edits false (Direct.slices c) compareBytes (byteSeparator none)
    Direct.Calls.insertBytes Direct.Calls.deleteBytes

end Ordered.Edit
