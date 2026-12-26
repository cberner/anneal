-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import JoinedSpec

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

-- Distinguish the builder of the merged siblings from the parent.
-- Swapping these two receivers would invalidate a call trace.
def nested := Data.fields [.token 10, unit]

def addNode (x : Child) :=
  Event.call Site.pushChild [nested, num x.1, .word x.2.toNat] unit
def addKey (id : Nat) (k : Bytes) :=
  Event.call id [nested, .bytes k] unit

def numberOf (q : Page) := Event.call Site.builtNumber [writable q] (num q)

namespace Merge

def inner (m : Merge) :=
  match m.job with
  | .leaf .. => leafBuilder
  | _ => nested

def checkAt (m : Merge) :=
  match m.job with
  | .leaf .. => 140
  | .child .. => 237
  | .group .. => 365

def slotInner (m : Merge) :=
  match m.job with
  | .leaf .. => 255
  | .child .. => 438
  | .group .. => 626

def decideAt (m : Merge) (out : Data) :=
  Run body_0 (success out) m.checkAt
    (Dispatch.pack (m.state (m.p.neighbor + 1) ++ [(m.slotInner, m.inner)]))

def split (m : Merge) (need : Prop) :=
  let id := match m.job with
    | .leaf .. => Site.splitLeafTest
    | _ => Site.splitBranchTest
  Event.call id [m.inner] (.test need)

def single (m : Merge) (q : Page) :=
  let id := match m.job with
    | .leaf .. => Site.buildLeaf
    | _ => Site.buildBranch
  [Event.call id [m.inner] (success (writable q)), numberOf q,
    pushChild (q, stale)]

def double (m : Merge) (p q : Page) (k : Bytes) :=
  let id := match m.job with
    | .leaf .. => Site.splitLeaf
    | _ => Site.splitBranch
  let pages := Event.call id [m.inner]
    (success (.fields [writable p, .bytes k, writable q]))
  let x := numberOf p
  let y := numberOf q
  let first := pushChild (p, stale)
  let next := pushChild (q, stale)
  let sep := pushKey Site.pushOwned k
  match m.job with
  | .leaf .. => [pages, sep, x, first, y, next]
  | _ => [pages, x, first, sep, y, next]

def branchStart (m : Merge) (n : Nat) :=
  let w := width m.p.c.keyWidth
  [Event.call Site.keyWidth [] w, .call Site.newBranch [allocator m.p.c, tracking, .word n, w] nested,
    Lift.readKey m.p.a m.p.low (m.p.key m.p.low)]

def send (m : Merge) (needed : Prop) : Joined → List Event
  | .one p => m.split needed :: m.single p
  | .two p k q => m.split needed :: m.double p q k

def output (m : Merge) (es : List Event) (need : Prop) (x : Joined) (out : Data) :=
  m.sweep (es ++ m.send need x) out

def delivers (m : Merge) (es : List Event) :=
  ∀ out rest, m.decideAt out rest → m.visit out m.beginAt (es ++ rest)

end Merge

def Choose (test : Prop) : Joined → Prop
  | .one _ => ¬test
  | .two .. => test

end TreeFlow.Repair

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

structure Pair where
  p : Parent
  page : Bytes
  ps : List Page
  ks : List Bytes

namespace Pair

def peer (a : Pair) : Branch :=
  ⟨a.p.c, a.p.number a.p.neighbor, a.page, a.ps, a.ks⟩
def count (a : Pair) := a.ps.length
def start (a : Pair) (x : Child) : Merge :=
  ⟨a.p, a.page, .child x a.ks.length⟩
def partialGroup (a : Pair) (b : Parts) : Merge :=
  ⟨a.p, a.page, .group b a.ks.length⟩

def inputs (a : Pair) (m : Merge) :=
  a.p.openParent ++
    [a.p.a.child a.p.neighbor m.q, m.request, .call Site.keyWidth [] (width a.p.c.keyWidth),
      a.peer.openPage, a.p.a.count, a.p.a.count]

def root (x : Child) : Parts := ⟨[x], []⟩

def link (a : Pair) := a.p.key a.p.low

def data (a : Pair) :=
  let q : Parent := ⟨a.peer, 0⟩
  Parts.mk (interval q.node 0 a.count) a.ks

def join (a : Pair) (b : Parts) :=
  if a.p.i < a.p.neighbor then
    Parts.mk (b.nodes ++ a.data.nodes) (b.keys ++ a.link :: a.ks)
  else
    Parts.mk (a.data.nodes ++ b.nodes) (a.ks ++ a.link :: b.keys)

def need (a : Pair) (b : Parts) :=
  let keys := (a.join b).keys
  splitBranch a.p.c keys.length keys.flatten.length

def push (a : Pair) (m : Merge) (calls : List Event) (n : Nat) :=
  let sep := addKey Site.pushSlice a.link
  let all := Event.call Site.pushAll [nested, a.peer.rd] unit
  a.peer.count :: (m.branchStart (a.count + n) ++
    if a.p.i < a.p.neighbor then calls ++ [sep, all]
    else all :: sep :: calls)

def one (a : Pair) (x : Child) := a.push (a.start x) [addNode x] 1

def group (a : Pair) (b : Parts) :=
  let calls := b.nodes.map addNode ++ b.keys.map (addKey Site.pushBorrowed)
  a.push (a.partialGroup b) calls b.nodes.length

def call (a : Pair) (m : Merge) (events : List Event) (b : Parts) (x : Joined)
    (out : Data) :=
  m.run out (a.inputs m ++ m.output events (a.need b) x out)

def choices (a : Pair) (m : Merge) (events : List Event) (b : Parts) :=
  ∀ x, Choose (a.need b) x → (∀ out, a.call m events b x out) ∧
    (x.Good a.p.c → a.p.Changed x)

-- The pending vectors come from finalize_branch_builder.
-- The peer is read from a live page at the chosen neighboring slot.
def Access (a : Pair) (d : Directory) (s : Store) :=
  a.p.Live d s ∧ d a.peer.p = some (.branch a.ps a.ks) ∧
    s a.peer.p = some a.page ∧ Keys a.ks

def Ready (a : Pair) (d : Directory) (s : Store) (b : Parts) :=
  let both := a.join b
  both.nodes.length = a.count + b.nodes.length ∧
    both.keys.length = a.ks.length + b.keys.length + 1 ∧
    Lift.Fits a.p.c both ∧ Lift.Packed a.p.c both d s

end Pair

def InnerLaw : Prop :=
  ∀ (a : Pair) d s, a.Access d s → a.p.Adjacent ∧ a.peer.Access ∧
    (∀ x : Child, x.1.valid → a.Ready d s (Pair.root x) ∧
      a.choices (a.start x) (a.one x) (Pair.root x)) ∧
    ∀ b, Parts.Fits a.p.c b → a.Ready d s b ∧
      a.choices (a.partialGroup b) (a.group b) b

end TreeFlow.Repair
