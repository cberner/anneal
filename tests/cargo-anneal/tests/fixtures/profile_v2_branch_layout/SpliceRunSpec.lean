-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceRiseSpec
import CursorSpec

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

-- Only search and allocator choices come from outside the caller.
-- The saved path supplies the original parent and slot at this step.
structure Frame where
  p : Parent
  routes : Bytes → Bytes → Bool
  own : Bool
  copy : Rebuild.Grant
  supply : Supply

structure Change extends Stage where
  releases : List Page

namespace Frame

def hop (a : Frame) : Driver.Hop := ⟨a.p, unit⟩
def stored (a : Frame) := Repack.key a.p a.p.i
def check (a : Frame) :=
  [Event.call Site.keyWidth [] (width a.p.c.keyWidth),
    a.p.a.openPage, Repack.asks a.p a.p.i]

def compareKeys (a : Frame) (key k : Bytes) :=
  Event.call Site.routes [.bytes key, .bytes k] (.test (a.routes key k = true))

def redir (a : Frame) (x : Arm) : Redirect :=
  ⟨a.p.a, a.p.i, a.p.number a.p.i, x.p, a.copy.p⟩

def direct (a : Frame) (x : Arm) (carry : Option Bytes) : Change :=
  let r := a.redir x
  let call := Event.call Site.redirect r.args (success (r.answer a.own))
  { nodes := [⟨r.returned a.own, stale, carry⟩]
    events := [a.p.a.readNumber, call]
    writes := r.requests a.own a.copy.buf
    releases := if r.copied a.own then [a.p.parent] else [] }

noncomputable def rebuild (a : Frame) (xs : List Arm) : Change :=
  let full := Repack.children a.p xs
  let ys := Level.parents a.p.c full a.supply
  { nodes := ys
    events := [.call Site.rebuildLevel (a.p.source (Level.vector xs))
                 (success (Level.vector ys)), a.p.a.readNumber]
    writes := Level.changes a.p.c full a.supply
    releases := [a.p.parent] }

-- No comparison when one side lacks a separator. An unknown stored
-- separator carries the replacement's own bound up the spine.
def decideOne (a : Frame) (x : Arm) : List Event × Option (Option Bytes) :=
  match a.stored with
  | none => ([Level.owned x.k], some x.k)
  | some k =>
    match x.k with
    | none => ([], some none)
    | some key => ([a.compareKeys key k], if a.routes key k then some none else none)

def routeAt (a : Frame) : List Arm → List Event × Option (Arm × Option Bytes)
  | [x] =>
    let (es, shortcut) := a.decideOne x
    (a.check ++ es, shortcut.map fun k => (x,k))
  | _ => ([], none)

noncomputable def action (a : Frame) (xs : List Arm) : Change :=
  match (a.routeAt xs).2 with
  | some (x, carry) => a.direct x carry
  | none => a.rebuild xs

def Fits (a : Frame) (d : Directory) (xs : List Arm) :=
  match (a.routeAt xs).2 with
  | some (x, _) =>
    (a.redir x).copied a.own = true →
      Storage a.p.c d a.copy.p a.copy.buf (BranchBuild.size a.p.c.keyWidth a.p.a.ks)
  | none =>
    Level.Grants a.p.c a.supply d 0 (Level.batches a.p.c (Repack.children a.p xs))

def Called (a : Frame) (xs : List Arm) :=
  match (a.routeAt xs).2 with
  | some (x, _) => (a.redir x).Call a.own
  | none =>
    let full := Repack.children a.p xs
    Repack.Rebuild a.p xs (Level.parents a.p.c full a.supply) ∧
      Level.Inputs a.p.c full ∧ Level.Build a.p.c full a.supply

end Frame

end TreeFlow.SpliceRun

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

def visited (fs : List Frame) := fs.map fun a => a.p.parent

def hops (fs : List Frame) := fs.map Frame.hop
def path (fs : List Frame) := Driver.path (hops fs)
def depth (fs : List Frame) := Event.call Site.pathLength [path fs] (.word fs.length)

def read (fs : List Frame) (i : Nat) (a : Frame) :=
  Event.call Site.pathStep [path fs, .word (fs.length - (i + 1))] a.hop.entry

-- The path is stored root first and consumed bottom up. An original
-- parent is retired only on a copy or rebuild. An in-place redirect
-- keeps its page number and is not in the pending releases.
noncomputable def ascendPath (fs : List Frame) :
    List Frame → Nat → List Arm → Change
  | [], _, xs => ⟨⟨xs, [], []⟩, []⟩
  | a :: more, i, xs =>
    let t := a.action xs
    let r := ascendPath fs more (i + 1) t.nodes
    { nodes := r.nodes
      events := depth fs :: read fs i a ::
        ((a.routeAt xs).1 ++ (t.events ++ r.events))
      writes := t.writes ++ r.writes
      releases := t.releases ++ r.releases }

def Open (c : Config) (d : Directory) (s : Store) (fs : List Frame) :=
  ∀ a, a ∈ fs → a.p.c = c ∧ a.p.Live d s

def Funded : List Frame → List Arm → Directory → Prop
  | [], _, _ => True
  | a :: more, xs, d =>
    a.Fits d xs ∧ Funded more (a.action xs).nodes (final d (a.action xs).writes)

def Stages (c : Config) : List Frame → List Arm → Prop
  | [], _ => True
  | a :: more, xs =>
    a.p.c = c ∧ a.p.Valid ∧ a.Called xs ∧
      Compact c (a.action xs).nodes ∧ Stages c more (a.action xs).nodes

def HeldAtEnd (d : Directory) (rs : List Request) (ps : List Page) :=
  ∀ p, p ∈ ps → ∃ node, final d rs p = some node

def Walk : Prop :=
  ∀ c d s fs xs, Supported c → Disjoint d → Present c s d →
    Open c d s fs → (visited fs).Nodup → Compact c xs → Funded fs xs d →
    let t := ascendPath fs fs 0 xs
    Driver.indexed (hops fs) ∧ Stages c fs xs ∧ Compact c t.nodes ∧
    t.releases.Sublist (visited fs) ∧ HeldAtEnd d t.writes t.releases ∧
    Verified c d s t.writes

end TreeFlow.SpliceRun

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

structure Old where
  leaf : Page
  root : Page
  checksum : Nat
  count : Nat
  frames : List Frame

structure Batch where
  c : Config
  entries : List Entry
  sep : Packing.Separator
  first : Supply
  higher : Supplies
  add : Nat
  source : Option Old

def retire (p : Page) : Request := ⟨p, .retire⟩
def stem (x : Splice.Child) : Arm := ⟨x.1, stale, some x.2⟩

def Encoder (c : Config) (sep : Packing.Separator) :=
  ∀ a b, Key c a → Key c b → Key c (sep a b)

namespace Batch

def count (b : Batch) := (b.source.map Old.count).getD 0
def below (b : Batch) := (b.source.map Old.frames).getD []
def removed (b : Batch) := (b.source.map fun o => [o.leaf]).getD []

def before (b : Batch) :=
  match b.source with
  | none => absent
  | some o => present (header o.root o.checksum o.count)

def prior (b : Batch) :=
  match b.source with
  | none => absent
  | some o => present (.fields [path o.frames, num o.leaf])

def initial (b : Batch) :=
  Dispatch.pack [(1, helper b.c), (2, b.prior), (3, Packing.buffer b.entries),
    (4, .word b.add), (1000, b.before)]

noncomputable def plan (b : Batch) := Packing.batches b.c b.entries
noncomputable def leaves (b : Batch) := Packing.stamps b.sep b.first 0 b.plan
noncomputable def requests (b : Batch) := Packing.writes b.first 0 b.plan
noncomputable def made (b : Batch) := b.leaves.map stem

noncomputable def spine (b : Batch) := ascendPath b.below b.below 0 b.made
noncomputable def releases (b : Batch) := b.removed ++ b.spine.releases
noncomputable def crown (b : Batch) :=
  climb b.c b.higher b.spine.nodes.length b.spine.nodes

noncomputable def log (b : Batch) :=
  b.requests ++ (b.spine.writes ++ (b.crown.writes ++ b.releases.map retire))

def fork (b : Batch) :=
  match b.source with
  | none => []
  | some o => [depth o.frames]

def takeBound (x : Splice.Child) := Repack.ownedBytes x.2

def Installed (b : Batch) (p : Page) :=
  let invoke := Event.call Site.replacement (Packing.replacementArgs b.c b.entries)
    (Packing.reply b.leaves)
  let count := b.count + b.add
  let events := Packing.count b.entries :: invoke :: (b.leaves.map takeBound ++
    (b.fork ++ (b.spine.events ++ (b.crown.events ++
      setRoot p 999 count :: b.releases.map (released b.c)))))
  Path body_13 (fun _ => False)
    (stores body_13 119 126 (success unit) (present (header p 999 count)))
    0 b.initial events

-- A buffer and its vector of nonempty ranges fit signed slice lengths.
-- The separate key limit also covers a promoted greatest key.
structure Inputs (b : Batch) (d : Directory) (s : Store) : Prop where
  supported : Supported b.c
  free : Disjoint d
  base : Present b.c s d
  live : b.entries ≠ []
  small : b.entries.length < 2 ^ 62
  sizes : Packing.Inputs b.c b.entries
  legal : ∀ x, x ∈ b.entries → Key b.c x.1
  encoder : Encoder b.c b.sep
  index : b.below.length < 2 ^ 63
  counted : Counted d b.count
  -- Each accepted insert extends the run once, between the retained
  -- leaf prefix and suffix. Only these new entries increase the count.
  added : ∃ l xs r, b.entries = l ++ xs ++ r ∧ b.add = xs.length
  old : ∀ p, p ∈ b.removed → ∃ rows, d p = some (.leaf rows)
  openPath : Open b.c d s b.below
  distinct : (b.removed ++ visited b.below).Nodup

-- Bind every grant to the directory after the preceding allocations.
-- Keep pages scheduled for release live until after the root store.
def SupplyFits (b : Batch) (d : Directory) :=
  let pending := final d b.requests
  let next := final pending b.spine.writes
  Packing.Grants b.c b.first d 0 b.plan ∧ Funded b.below b.made pending ∧
    Space b.c b.higher b.spine.nodes.length b.spine.nodes next

def Audit (b : Batch) :=
  Packing.LeafPlan b.c b.entries ∧
  Packing.Replacement b.c b.entries b.first b.sep ∧
  Compact b.c b.made ∧ Driver.indexed (hops b.below) ∧
  Stages b.c b.below b.made ∧ Compact b.c b.spine.nodes ∧
  Levels b.c b.higher b.spine.nodes.length b.spine.nodes

end Batch

def Law : Prop :=
  ∀ b : Batch, ∀ d s, b.Inputs d s → b.SupplyFits d →
    b.Audit ∧ Verified b.c d s b.log ∧
    ∃ x, b.crown.nodes = [x] ∧ b.Installed x.p ∧
      ∃ node, final d b.log x.p = some node

end TreeFlow.SpliceRun
