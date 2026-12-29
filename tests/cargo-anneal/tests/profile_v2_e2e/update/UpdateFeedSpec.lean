-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryPrimitiveRunSpec
import ObservedCoverageSpec

namespace Update.Feed
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog
open TreeFlow.Rebuild (Grant)
open Direct.Primitive (Action Success Returns)

-- The client supplies only ownership and reservations. The probe reads
-- the actual page from the transaction, including the separator table.
structure Supply where
  owns : Page → Bool
  reserve : Nat → Nat → Grant

def Supply.input (f : Supply) (c : Config) (cmp : Compare) : Direct.Primitive.Feed :=
  ⟨fun _ bs k branch => probe c cmp k bs branch, f.owns, f.reserve⟩

-- A public observation need not predict the internal stack. The direct
-- reply, controller and two caller frames all belong to this invocation.
structure Trace where
  reply : Data
  controller : Direct.Observation
  inner : Call.Return
  outer : Call.Return

def Trace.visit (x : Trace) (children : List Data) : Call.Visit :=
  ⟨x.reply, children, x.controller, x.inner, x.outer⟩

def Trace.ran (x : Trace) (m : Call.Method) (b : Direct.Instance) (init : Regs)
    (services : Data → List Event) (cell : Option Data) :=
  x.controller.Ran m.config b init ∧
  x.controller.Accepts (!m.fixed) (services x.reply) cell ∧
  m.inner.run m x.controller.result x.controller.root x.inner ∧
  ∃ mid, x.inner.cell = some mid ∧ m.outer.run m x.inner.value mid x.outer

structure Added (σ : Type) where
  trace : Trace
  suffix : List Request
  after : σ

-- The recursive reply uses only the computed leaf slot. The observed
-- controller decides whether it uses a reservation at the root. Read
-- the suffix of the write log from that controller's actual calls.
noncomputable def adding {σ : Type} (a : Direct.Backend σ) (fixed : Bool)
    (b : Direct.Instance) (c : Config) (x : σ) (n : Nat)
    (pair : Direct.Reads.Path × Grant) (o : Added σ) :=
  let w := pair.1
  let src := w.up.a
  let m := Call.insertMethod fixed src n
  let init := initial src.c (.bytes src.k) (.bytes src.v) m.before
  o.trace.reply = success (Call.response w (Call.slotValue w)).arg ∧
  o.trace.ran m b init (Call.contacts { src with n := n } pair.2.p) none ∧
  Call.rootWrites pair.2.buf o.trace.controller.events = some o.suffix ∧
  Direct.Run a c x (w.up.rs ++ o.suffix) o.after

structure Taken (σ : Type) where
  trace : Trace
  cell : Data
  events : List Event
  suffix : List Request
  held : σ
  after : σ

-- The physical slot comes from the page probe. The finish controller
-- consumes the same reply as the public call. The pre-drop state is
-- both the end of the backend run and the start of the release.
def taking {σ : Type} (a : Direct.Backend σ) (fixed : Bool)
    (b : Direct.Instance) (c : Config) (x : σ) (k : Bytes) (sum n : Nat)
    (item : RemovePath.Job × Direct.Cuts.Path × Grant) (o : Taken σ) :=
  let j := item.1
  let u := item.2.1.up j
  let m := Call.deleteMethod fixed c u.t k sum n
  (∃ i v, j.a.ids = [i] ∧ j.xs[i]? = some (k, v) ∧
    o.trace.reply = Guard.reply u.r.arg
      (Guard.payload c j.a.p j.a.page i v (Guard.source j))) ∧
  o.trace.ran m b (Driver.initial c k true m.before)
    (Call.deleteCalls c u.t k n) (some o.cell) ∧
  Publish.Closed (!fixed) c (n - 1) j item.2.2 m.before o.trace.reply
    o.events o.cell o.suffix ∧
  Direct.Run a c x (u.rs ++ o.suffix) o.held ∧
  Direct.Release a c o.held j o.after

-- Progress asks only about the primitive responses, with no test on
-- the resulting path. Supply the checked internal execution as output.
-- The second clause accepts *any* public run driven by these replies.
def Checked {α β : Type} (service : Action α) (evidence : α → Prop)
    (run : α → β → Prop) (post : β → Prop) :=
  Success service →
    (∃ result, Returns service result ∧ evidence result) ∧
    Call.Enabled (fun call => service (fun result => run result call)) post

def Inserts (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (b : Direct.Instance) (post : Post) :=
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    ∀ h v (f : Supply) sum k value,
      Starts c d (a.read x) h v →
      Checked (Direct.Primitive.insert (f.input c cmp) pick d (a.read x)
        c h v.root sum k value)
        (fun z => Call.Inserted a fixed b c post x d h v z.1 z.2)
        (adding a fixed b c x v.rows.length)
        (fun o =>
          let old := lookup k v.rows
          Call.Reads fixed (a.read o.after) o.trace.outer.value old ∧
          ∃ q n, o.trace.outer.cell = some (Call.headerOf q n) ∧
            post (a.read x) h (some v) k (some value) old (a.read o.after) (some q) n)

def Deletes (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (b : Direct.Instance) (post : Post) :=
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    ∀ h v (f : Supply) k (sum : BitVec 128),
      Starts c d (a.read x) h v → Point.typed fixed k →
      Checked (Direct.Primitive.delete (f.input c cmp) pick d (a.read x)
        c h v.root k true)
        (fun z => Call.Deleted a fixed b c pick post x d h v k sum z.1 z.2.1 z.2.2)
        (taking a fixed b c x k sum.toNat v.rows.length)
        (fun o =>
          let old := lookup k v.rows
          let n := v.rows.length - 1
          Call.Reads fixed (a.read o.held) o.trace.outer.value old ∧
          ∃ q, o.trace.outer.cell = some (RemovePath.endRoot n q) ∧
            post (a.read x) h (some v) k none old (a.read o.after) q n)

-- No descent is supplied on a miss either. Missed quantifies over
-- all visits and identifies the exact unchanged receiver and store.
def Misses (fixed : Bool) (c : Config) (cmp : Compare)
    (b : Direct.Instance) (post : Post) :=
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    ∀ h v (f : Supply) k (sum : BitVec 128),
      Starts c d (a.read x) h v → Point.typed fixed k →
      let op := Direct.Primitive.miss (f.input c cmp) d (a.read x) c h v.root k
      Success op → ∃ t, Returns op t ∧ Call.Missed a fixed b c post x h v k sum t

-- Empty calls take no recursive service. A first insert consumes just
-- its fresh buffer and page number. Empty deletion consumes neither.
def Verified (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) (post : Post) :=
  Inserts fixed c cmp pick ins post ∧ Deletes fixed c cmp pick del post ∧
  Misses fixed c cmp del post ∧
  (∀ s k, Point.typed fixed k → Call.Empty fixed c del post s k) ∧
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    ∀ q buf k v, RemovePath.Inputs c d (a.read x) → Input c k v →
      Storage c d q buf (leafSize c [(k, v)]) →
      Call.Created a fixed ins c post x q buf k v

end Update.Feed
