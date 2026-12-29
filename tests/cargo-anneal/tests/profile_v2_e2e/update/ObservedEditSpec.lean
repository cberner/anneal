-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ObservedCallSpec
import PublishInsertSpec
import PublishRootSpec

namespace Update.Call
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog
open TreeFlow.Rebuild (Grant)

-- The page services answer the root read and the optional builder
-- calls. The suspended recursive call receives the reported tuple.
def canonical (a : Source) (r : Result) (q : Child) (answer : Data) :=
  readRoot a :: Event.call Site.descendInsert (a.call true) answer ::
    (Direct.topCalls a r q).1.drop 2

-- Use the returned tuple for both the optional split and the
-- header count. Only a split consults the root reservation.
def contacts (a : Source) (reserve : Page) (answer : Data) :=
  match Publish.decode answer with
  | none => []
  | some r =>
    let q := if r.sibling.isSome then (reserve, stale) else r.left
    canonical a r q answer

def insertMethod (fixed : Bool) (src : Source) (n : Nat) :=
  put fixed src.c (present (header src.p src.sum.toNat n)) src.k src.v

def inserting (fixed : Bool) (b : Direct.Instance) (n : Nat)
    (a : Source) (reserve : Page) (ps : List Frame.Code) :=
  let m := insertMethod fixed a n
  let init := initial a.c (.bytes a.k) (.bytes a.v) m.before
  m.run b init (some (Frame.pushed ps)) (contacts { a with n := n } reserve) none

-- Start every recursive worker at block zero. Each parent consumes
-- the child tuple from this same call. The interpreter reads the
-- caller's arguments and the recorded services in execution order.
def fromEntry (fixed : Bool) (b : Direct.Instance) (n : Nat)
    (a : Source) (reserve : Page) (ps : List Frame.Code) :=
  let m := insertMethod fixed a n
  let init := initial a.c (.bytes a.k) (.bytes a.v) m.before
  m.run b init (some (Frame.Reports ps)) (contacts { a with n := n } reserve) none

-- Run the full workers with the values returned by their callees.
-- The controller also consumes the reported top-level value. No
-- equality to an expected recursive answer is a premise on the visit.
def fromChildren (fixed : Bool) (b : Direct.Instance) (n : Nat)
    (a : Source) (reserve : Page) (ps : List Frame.Code) :=
  let m := insertMethod fixed a n
  let init := initial a.c (.bytes a.k) (.bytes a.v) m.before
  m.run b init (some (Frame.Nested ps)) (contacts { a with n := n } reserve) none

-- The constructor reads only the slot of the opened leaf. In
-- particular no lookup on the input map occurs in the replay.
def slotValue (w : Direct.Reads.Path) : Option Bytes :=
  if w.tip.found then some w.tip.kv.2 else none

-- Select the constructor from the local service, without inspecting
-- the log. An in-place edit saves the bytes before writing. A patch
-- keeps the old page. A rebuild may need a snapshot of an owned page.
def origin : Direct.Reads.Path → Guard.Kind
  | .branch _ _ down => origin down
  | .leaf _ .edit | .leaf _ (.large ..) | .leaf _ (.append ..) => .copy
  | .leaf _ (.copy _) => .retained
  | .leaf t (.single _) | .leaf t (.split ..) =>
      if t.own then .shared else .retained

def fromPage (w : Direct.Reads.Path) :=
  let t := w.tip
  match slotValue w with
  | none => guard 11
  | some v => Guard.payload t.a.c t.a.p t.a.page t.x.i v (origin w)

noncomputable def prior (w : Direct.Reads.Path) : Option Bytes → Data
  | none => guard 11
  | some v => Guard.returned w v

noncomputable def response (w : Direct.Reads.Path) : Option Bytes → Result
  | none => w.up.r
  | some v => Guard.fill w.up.r (Guard.returned w v)

def headerOf (q : Child) (n : Nat) := present (header q.1 q.2.toNat n)

-- Read the optional root publication directly from the recorded
-- builder arguments and the new page number. The only external
-- data here are the original contents of the reserved buffer.
def rootWrites (buf : Bytes) (events : List Event) : Option (List Request) :=
  match events.drop 2 with
  | [.call id _ _] => if id == Site.newRoot then some [] else none
  | [.call width _ _, .call create _ _, .call l [_, x, .word a] _,
      .call key [_, .bytes k] _, .call r [_, y, .word b] _,
      .call build _ _, .call number _ page, .call header _ _] => do
    if width == Site.keyWidth && create == Site.newBranch && l == Site.pushChild &&
        key == Site.pushBorrowed && r == Site.pushChild && build == Site.buildBranch &&
        number == Site.builtNumber && header == Site.newRoot then
      let left ← Publish.number x
      let right ← Publish.number y
      let dst ← Publish.number page
      let node := fork (left, BitVec.ofNat 128 a) k (right, BitVec.ofNat 128 b)
      some [⟨dst, node.build buf⟩]
    else none
  | _ => none

-- Supply the backend with the operations recovered from the
-- completed invocation, including its recursive returns.
noncomputable def publications (ctx : List Publish.Context)
    (ps : List Frame.Code) (buf : Bytes) (v : Visit) : Option (List Request) := do
  let lower ← Publish.writes ctx ps (v.reply :: v.children)
  let upper ← rootWrites buf v.controller.events
  some (lower ++ upper)

structure Insertion (σ : Type) where
  visit : Visit
  requests : List Request
  after : σ

def Inserted {σ : Type} (a : Direct.Backend σ) (fixed : Bool)
    (b : Direct.Instance) (c : Config) (post : Post) (x : σ) (d : Directory)
    (h : Nat) (t : View) (w : Direct.Reads.Path) (g : Grant) :=
  let u := w.up
  let root := u.install g
  let n := t.rows.length
  let old := lookup u.a.k t.rows
  let r := response w old
  let m := insertMethod fixed u.a n
  let ctx := Publish.context w
  ∃ ps, Frame.Issued (!fixed) (fromPage w) d (a.read x) w.tip w.base.2
      u.a true u.ids u.rs ps ∧
    Frame.Layers (!fixed) (fromPage w) (a.read x) w ps ∧
    (∃ es, Frame.Entered (!fixed) w.tip u.a true ps es ∧
      (∀ obs, fromEntry fixed b n u.a g.p es obs ↔ inserting fixed b n u.a g.p ps obs) ∧
      ∀ obs, fromChildren fixed b n u.a g.p es obs ↔ inserting fixed b n u.a g.p ps obs) ∧
    (∀ obs, inserting fixed b n u.a g.p ps obs →
      rootWrites g.buf obs.controller.events = some root.2 ∧
      publications ctx ps g.buf obs = some (u.rs ++ root.2)) ∧
    Enabled (fun i : Insertion σ =>
      inserting fixed b n u.a g.p ps i.visit ∧
      publications ctx ps g.buf i.visit = some i.requests ∧
      Direct.Run a c x i.requests i.after)
    (fun i =>
      i.requests = u.rs ++ root.2 ∧
      m.returns i.visit (success r.arg) (success (.fields [r.saved, guard 0]))
        r.saved (headerOf root.1 (u.r.length n)) ∧
      slotValue w = old ∧ Reads fixed (a.read i.after) i.visit.outer.value old ∧
      post (a.read x) h (some t) u.a.k (some u.a.v) old (a.read i.after)
        (some root.1) (u.r.length n))

structure Deletion (σ : Type) where
  changes : List Request
  events : List Event
  suffix : List Request
  cell : Data
  visit : Visit
  held : σ
  after : σ

def deleteMethod (fixed : Bool) (c : Config) (t : Driver.Search)
    (k : Bytes) (sum n : Nat) :=
  cut fixed c (present (header t.p sum n)) k

def deleteCalls (c : Config) (t : Driver.Search) (k : Bytes) (n : Nat)
    (answer : Data) : List Event :=
  match Publish.removed answer with
  | none => []
  | some res =>
    [Driver.loaded c t.p t.image,
      .call Site.descendDelete (Driver.Args c t.p t.image k true) answer,
      Driver.finish c res (n - 1)]

def deleting (fixed : Bool) (b : Direct.Instance) (c : Config)
    (route : Publish.Route) (k : Bytes) (sum n : Nat)
    (guard cell : Data) (changes : List Request) :=
  let t := route.search
  let m := deleteMethod fixed c t k sum n
  m.run b (Driver.initial c k true m.before)
    (some fun ys => Publish.charged (!fixed) c k guard route ys changes)
    (deleteCalls c t k n) (some cell)

-- The caller may observe any cell produced by the finish controller
-- and any successful release of the value it was actually given.
def Deleted {σ : Type} (a : Direct.Backend σ) (fixed : Bool)
    (b : Direct.Instance) (c : Config) (pick : Separator) (post : Post)
    (x : σ) (d : Directory) (h : Nat) (t : View) (k : Bytes) (sum : BitVec 128)
    (j : RemovePath.Job) (w : Direct.Cuts.Path) (g : Grant) :=
  let u := w.up j
  let root := Direct.Cuts.install g u.r
  let n := t.rows.length
  let m := deleteMethod fixed c u.t k sum.toNat n
  let old := lookup k t.rows
  let cell := RemovePath.endRoot (n - 1) root.1
  Direct.Pulled pick j d (a.read x) w u ∧
  Direct.Repair.Ascend (!fixed) j d (a.read x) u.t u.hs u.r u.rs u.ids ∧
  ∃ i v ps route, j.a.ids = [i] ∧ j.xs[i]? = some (k, v) ∧
    let guard := Guard.payload c j.a.p j.a.page i v (Guard.source j)
    Frame.CutCalls (!fixed) true c k guard u.t ps ∧
    Publish.Accounts (!fixed) c k guard u.t u.rs j w route ∧
    (∀ ys rs, Publish.charged (!fixed) c k guard route ys rs →
      (ys.head? = some (Guard.reply u.r.arg guard) ∧ rs = u.rs) ∧
        Publish.reconstructed (!fixed) c k guard route ys rs) ∧
    Enabled (fun r : Deletion σ =>
      deleting fixed b c route k sum.toNat n guard r.cell
        r.changes r.visit ∧
      Publish.Closed (!fixed) c (n - 1) j g m.before r.visit.reply
        r.events r.cell r.suffix ∧
      Direct.Run a c x (r.changes ++ r.suffix) r.held ∧
      Direct.Release a c r.held j r.after)
    (fun r =>
      r.changes = u.rs ∧ r.events = Direct.Replay.services (!fixed) c (n - 1) u.r g.p ∧
      r.suffix = root.2 ∧ r.cell = cell ∧ old = some v ∧
      m.returns r.visit (Guard.reply u.r.arg guard) (success (present guard))
        (present guard) cell ∧
      Reads fixed (a.read r.held) r.visit.outer.value old ∧
      Guard.Drops fixed c guard j i ∧ Direct.Run a c r.held j.pending r.after ∧
      post (a.read x) h (some t) k none old (a.read r.after) root.1 (n - 1))

end Update.Call
