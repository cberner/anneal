-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceRunSpec
import CursorSpec

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

-- The cursor replaces a contiguous run of children of one parent.
-- Its buffer holds the ordered subsequence of surviving entries.
structure Band where
  lo : Nat
  hi : Nat
  rows : List Entry

structure Work where
  p : Parent
  saved : Nat
  hi : Nat
  rows : List Entry
  old : Nat → List Entry
  page : Nat → Bytes
  root : Page
  sum : Nat
  count : Nat
  removed : Nat
  above : List Driver.Hop
  sep : Packing.Separator
  grants : Packing.Supply

namespace Work

def c (w : Work) := w.p.c
def initial (w : Work) : Band := ⟨w.p.i, w.hi, w.rows⟩

def contents (w : Work) : Nat → Nat → List Entry
  | _, 0 => []
  | i, n+1 => w.old i ++ w.contents (i+1) n

def original (w : Work) := w.contents w.p.i (w.hi - w.p.i)
def all (w : Work) := w.contents 0 w.p.n

def savedPath (w : Work) :=
  Driver.Hop.mk ⟨w.p.a, w.saved⟩ gone :: w.above

def args (w : Work) :=
  Dispatch.pack [(1, helper w.c), (2, Driver.path w.savedPath),
    (3, .range w.p.i w.hi), (4, Packing.buffer w.rows), (5, .word w.removed),
    (1000, present (header w.root w.sum w.count))]

def opening (w : Work) :=
  [Driver.length w.savedPath, Driver.step w.savedPath 0 (Driver.Hop.mk ⟨w.p.a, w.saved⟩ gone),
    w.p.a.readNumber, .call Site.keyWidth [] (width w.c.keyWidth),
    w.p.a.openPage, w.p.a.count, Packing.count w.rows]

def budget (w : Work) :=
  Event.call Site.pageSize [allocator w.c] (.word w.c.pageSize)

noncomputable def probe (w : Work) :=
  [Packing.count w.rows,
    .call Site.bufferedBytes [Packing.buffer w.rows] (.word (payload w.rows)),
    .call Site.keyWidth [] (width w.c.keyWidth),
    .call Site.valueWidth [] (width w.c.valueWidth),
    w.budget, Packing.threshold w.c w.rows]

def large (w : Work) (i : Nat) :=
  LeafEdit.count (w.page i) = 1 ∧ w.c.pageSize ≤ LeafEdit.total w.c (w.page i)

def visits (w : Work) (i : Nat) :=
  let q := w.p.number i
  [w.p.a.child i q, Driver.loaded w.c q (w.page i)] ++
    opened w.c q (w.page i) ++
    [w.budget, .call Site.isLarge [view w.c (w.page i), .word w.c.pageSize]
      (.test (w.large i))]

def extend (w : Work) (i : Nat) :=
  if i = w.hi then Band.mk w.p.i (w.hi+1) (w.rows ++ w.old i)
  else Band.mk (w.p.i-1) w.hi (w.old i ++ w.rows)

def join (w : Work) (i : Nat) :=
  Event.call Site.extend [Packing.buffer w.rows, view w.c (w.page i),
    .test (i = w.hi)] (Packing.buffer (w.extend i).rows)

noncomputable def observe (w : Work) (i : Nat) : List Event × Band :=
  if i < w.p.n then
    if LeafEdit.count (w.page i) = 1 ∧ w.c.pageSize ≤ LeafEdit.total w.c (w.page i)
    then (w.visits i, w.initial)
    else (w.visits i ++ [w.join i], w.extend i)
  else ([], w.initial)

noncomputable def choose (w : Work) : List Event × Band :=
  if 0 < w.rows.length then
    if leafSize w.c w.rows < Nat.div w.c.pageSize 3 then
      let next := w.observe (if w.p.i = 0 then w.hi else w.p.i - 1)
      (w.probe ++ next.1, next.2)
    else (w.probe, w.initial)
  else ([], w.initial)

noncomputable def selected (w : Work) := w.choose.2

structure Inputs (w : Work) (d : Directory) (s : Store) : Prop where
  valid : w.p.Live d s
  range : w.p.i < w.hi ∧ w.hi ≤ w.p.n
  originals : ∀ i, i < w.p.n →
    d (w.p.number i) = some (.leaf (w.old i)) ∧
      s (w.p.number i) = some (w.page i)
  sequence : w.rows.Sublist w.original
  amount : w.rows.length + w.removed = w.original.length
  order : ordered w.c w.all
  legal : ∀ x, x ∈ w.all → StoredRow w.c x.1 x.2
  encoder : SpliceRun.Encoder w.c w.sep
  bound : w.original.length ≤ w.count
  path : w.savedPath.length < 2^64
  tags : ∀ h, h ∈ w.above → Driver.Returned h.after

end Work

end TreeFlow.Window

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

def pages (p : Parent) : Nat → Nat → List Page
  | _, 0 => []
  | i, n+1 => p.number i :: pages p (i+1) n

def readsAt (p : Parent) : Nat → Nat → List Event
  | _, 0 => []
  | i, n+1 => p.a.child i (p.number i) :: readsAt p (i+1) n

def keyCall (site : Nat) (j count : Nat) (k : Bytes) :=
  if j + 1 < count then [pushKey site k] else []

def oldPush (p : Parent) (count : Nat) : Nat → Nat → Nat → List Event
  | _, _, 0 => []
  | i, j, n+1 =>
    p.readNode i ++ Repack.asks p i :: pushChild (p.node i) ::
      (keyCall Site.pushSlice j count (Repack.original p i).key ++
        oldPush p count (i+1) (j+1) n)

def fresh (count : Nat) : Nat → List Splice.Child → List Event
  | _, [] => []
  | j, x :: more =>
    pushChild (x.1, stale) :: (keyCall Site.pushBorrowed j count x.2 ++
      fresh count (j+1) more)

def parts (xs : List Arm) : Parts :=
  ⟨xs.map (fun x => (x.p, x.sum)), xs.dropLast.map Arm.key⟩

def unwind (w : Work) : List Driver.Hop → Nat → Data → List Event
  | [], _, _ => []
  | h :: more, i, res =>
    Event.call Site.pathStep
      [Driver.path w.savedPath, .word (w.above.length - (i+1))] h.entry ::
        h.apply w.c res :: unwind w more (i+1) h.after

namespace Band

def width (z : Band) := z.hi - z.lo
def remaining (z : Band) (p : Parent) := p.n - z.hi
def ids (z : Band) (p : Parent) := pages p z.lo z.width
def remove (z : Band) (p : Parent) := readsAt p z.lo z.width

def arms (z : Band) (p : Parent) (rs : List Splice.Child) :=
  Repack.keepNodes p 0 z.lo ++ rs.map stem ++
    Repack.keepNodes p z.hi (z.remaining p)

def total (z : Band) (p : Parent) (rs : List Splice.Child) :=
  p.n - z.width + rs.length

def rebuild (z : Band) (p : Parent) (rs : List Splice.Child) (out : Data) :=
  let n := z.total p rs
  if n = 0 then [] else
    [Event.call Site.keyWidth [] (Dispatch.width p.c.keyWidth), Branch.create p.c n] ++
      (oldPush p n 0 0 z.lo ++ (fresh n z.lo rs ++
        (oldPush p n z.hi (z.lo + rs.length) (z.remaining p) ++ p.finalize out)))

def Inside (z : Band) (p : Parent) := z.lo < z.hi ∧ z.hi ≤ p.n

end Band

namespace Work

noncomputable def plan (w : Work) := Packing.batches w.c w.selected.rows
noncomputable def leaves (w : Work) := Packing.stamps w.sep w.grants 0 w.plan
noncomputable def requests (w : Work) := Packing.writes w.grants 0 w.plan
noncomputable def nodes (w : Work) := w.selected.arms w.p w.leaves
noncomputable def ids (w : Work) := w.selected.ids w.p

def tail (w : Work) (ps : List Page) (out : Data) :=
  let top := Driver.top w.above out
  unwind w w.above 0 out ++
    Driver.finish w.c top (w.count - w.removed) ::
      w.p.close :: ps.map (released w.c)

def Executed (w : Work) (out : Data) :=
  let z := w.selected
  let call := Event.call Site.replacement (Packing.replacementArgs w.c z.rows)
    (Packing.reply w.leaves)
  Run body_12 (success unit) 0 w.args (w.opening ++ (w.choose.1 ++ call ::
    (z.remove w.p ++ (z.rebuild w.p w.leaves out ++ w.tail w.ids out))))

end Work

end TreeFlow.Window
