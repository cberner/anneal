-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InnerSpec
import RootWriteSpec
import BatchWriteSpec
import RepairDropSpec

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

structure Leaves where
  p : Parent
  page : Bytes
  peer : Bytes
  ids : List Nat
  single : Bool
  q : Page

namespace Leaves

def c (a : Leaves) := a.p.c
def old (a : Leaves) := a.p.number a.p.i
def cut (a : Leaves) : Cut := ⟨a.c, a.old, a.page, a.ids, a.q⟩

def pick (a : Leaves) : Nat × Data :=
  match a.single, a.ids with
  | true, [i] => (0, .word i)
  | _, _ => (1, indices a.ids)

def sel (a : Leaves) := Data.tagged a.pick.1 [a.pick.2]

def m (a : Leaves) : Merge :=
  ⟨a.p, a.peer, .leaf a.page a.pick.1 a.pick.2 a.ids.length⟩

def rd (a : Leaves) := view a.c a.peer
def n (a : Leaves) := LeafEdit.count a.peer
def large (a : Leaves) := a.n = 1 ∧ a.c.pageSize ≤ LeafEdit.total a.c a.peer

def kw (a : Leaves) := Event.call Site.keyWidth [] (width a.c.keyWidth)
def vw (a : Leaves) := Event.call Site.valueWidth [] (width a.c.valueWidth)
def budget (a : Leaves) := Event.call Site.pageSize [allocator a.c] (.word a.c.pageSize)
def peerCount (a : Leaves) := Event.call Site.pairCount [a.rd] (.word a.n)

def before (a : Leaves) :=
  let count := Event.call Site.pairCount [a.cut.rd] (.word a.cut.n)
  a.p.openParent ++
    [a.kw, a.vw, .call Site.newLeafView [.bytes a.page, width a.c.keyWidth,
      width a.c.valueWidth] a.cut.rd, count, count,
      .call Site.removedCount [a.sel] (.word a.ids.length)]

def lookup (a : Leaves) :=
  [a.p.a.count, a.p.a.child a.p.neighbor a.m.q, a.m.request] ++
    opened a.c a.m.q a.peer ++
    [a.budget, .call Site.isLarge [a.rd, .word a.c.pageSize] (.test a.large)]

def enter (a : Leaves) (out : Data) :=
  Run body_0 (success out) 91 (Dispatch.pack
    (a.p.initial ++ a.m.stage ++ [(173, .test a.large)]))

def past (a : Leaves) (out : Data) (es : List Event) :=
  a.m.run out (a.before ++ (a.lookup ++ es))

def mix (a : Leaves) :=
  let rows := Finish.push a.cut a.sel
  let all := Event.call Site.exceptOne [leafBuilder, a.rd, absent] unit
  [a.peerCount, a.kw, a.vw, newLeaf a.c (a.cut.kept + a.n)] ++
    if a.p.i < a.p.neighbor then [rows, all] else [all, rows]

def union (a : Leaves) (xs ys : List Entry) :=
  if a.p.i < a.p.neighbor then xs ++ ys else ys ++ xs

def combine (a : Leaves) (xs ys : List Entry) (x : Joined) (out : Data) :=
  let both := a.union (a.cut.survivorsOf xs) ys
  a.past out (a.p.a.count :: a.m.output a.mix (Rebuild.divide a.c both) x out)

-- A large singleton remains in its old slot. Only the other child
-- changes, with a freshly written image and the dirty checksum.
def spare (a : Leaves) (out : Data) :=
  let make := Event.call Site.buildLeaf [leafBuilder] (success (writable a.q))
  let replace := Branch.replace a.p.i a.q
  a.past out ([a.kw, a.vw, newLeaf a.c a.cut.kept, Finish.push a.cut a.sel,
    make, Event.call Site.pushAll [branchBuilder, a.p.a.rd] unit, numberOf a.q, replace] ++
      a.p.finalize out ++ [a.p.close])

def exchanged (a : Leaves) : Parts :=
  ⟨(interval a.p.node 0 a.p.n).set a.p.i (a.q, stale), a.p.a.ks⟩

end Leaves

end TreeFlow.Repair

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

namespace Leaves

-- Read the saved image and its deletion plan in the state before
-- retirement. Look up the parent and sibling again in the current
-- store, where the retired page number is available for allocation.
structure Saved (a : Leaves) (d : Directory) (s : Store)
    (xs : List Entry) : Prop where
  free : Disjoint d
  base : Present a.c s d
  found : d a.old = some (.leaf xs)
  image : s a.old = some a.page
  nonempty : a.ids ≠ []
  legal : Legal xs.length a.ids
  one : a.single = true → ∃ i, a.ids = [i]
  choice : a.cut.choice = .merge

structure Available (a : Leaves) (d : Directory) (s : Store)
    (ys : List Entry) : Prop where
  live : a.p.Live d s
  found : d a.m.q = some (.leaf ys)
  image : s a.m.q = some a.peer

def Isolated (a : Leaves) (d : Directory) (s : Store) (xs : List Entry) :=
  (∀ out, a.spare out) ∧
    ∀ old, Storage a.c d a.q old (keyStart a.c a.cut.kept + a.cut.bytes) →
      Verified a.c d s [⟨a.q, .buildLeaf old (a.cut.survivorsOf xs)⟩] ∧
      Finalized a.c a.exchanged

def Combined (a : Leaves) (d : Directory) (s : Store) (xs ys : List Entry) :=
  let both := a.union (a.cut.survivorsOf xs) ys
  both.length = a.cut.kept + a.n ∧
    Rebuild.Fit a.c both ∧ Rebuild.Packed a.c d s both ∧
    ∀ x, Choose (Rebuild.divide a.c both) x →
      (∀ out, a.combine xs ys x out) ∧ (x.Good a.c → a.p.Changed x)

end Leaves

def NearLaw : Prop :=
  ∀ (a : Leaves) d s xs d' s' ys, a.Saved d s xs → a.Available d' s' ys →
    a.p.Adjacent ∧ Fields.LeafFields a.c a.page xs ∧
    Fields.LeafFields a.c a.peer ys ∧
    a.sel = Finish.selector a.single a.ids ∧ Finish.Selected a.cut a.single ∧
    1 < a.cut.n ∧ a.ids.length ≤ a.cut.n ∧
    (a.large → a.Isolated d' s' xs) ∧
    (¬a.large → Pairs xs → Pairs ys → ordered a.c (a.union xs ys) →
      a.Combined d' s' xs ys)

def Law : Prop := Redirected ∧ Deleted ∧ FinalizeLaw ∧ InnerLaw ∧ NearLaw

end TreeFlow.Repair
