-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RepairSpec

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

namespace Parent

def neighbor (p : Parent) := if p.i = 0 then 1 else p.i - 1
def low (p : Parent) := min p.i p.neighbor
def high (p : Parent) := max p.i p.neighbor

-- The bounds proof gives a matching entry at every read. Pad only
-- the mathematical functions outside their domains.
def number (p : Parent) (i : Nat) := (p.a.ps[i]?).getD p.parent
def key (p : Parent) (i : Nat) := (p.a.ks[i]?).getD []
def node (p : Parent) (i : Nat) : Child := (p.number i, p.a.sum i)

def Reads (p : Parent) :=
  (∀ i, i < p.n → p.a.ps[i]? = some (p.number i) ∧ (p.number i).valid) ∧
  (∀ i, i < p.n - 1 → p.a.ks[i]? = some (p.key i) ∧ Key p.c (p.key i))

structure Adjacent (p : Parent) : Prop where
  valid : p.Valid
  peer : p.neighbor < p.n
  consecutive : p.high = p.low + 1
  order : (p.i = p.low ∧ p.neighbor = p.high) ∨
    (p.i = p.high ∧ p.neighbor = p.low)
  both : p.high < p.n
  reads : p.Reads

def readNode (p : Parent) (i : Nat) :=
  [p.a.child i (p.number i), p.a.checksum i]

def readKey (p : Parent) (i : Nat) :=
  [Lift.readKey p.a i (p.key i), pushKey Site.pushSlice (p.key i)]

def afterChild (p : Parent) (i : Nat) :=
  p.a.count :: if i < p.n - 1 then p.readKey i else []

def unchanged (p : Parent) (i : Nat) :=
  p.readNode i ++ pushChild (p.node i) :: p.afterChild i

def span (p : Parent) (i : Nat) : Nat → List Event
  | 0 => []
  | n + 1 => p.unchanged i ++ p.span (i + 1) n

def beyond (p : Parent) := p.n - (p.high + 1)

end Parent

-- A pending deletion carries the saved leaf and selector, a single
-- child with its checksum, or the exact underfull branch vectors.
inductive Pending where
  | leaf (page : Bytes) (tag : Nat) (arg : Data) (removed : Nat)
  | child (x : Child) (keys : Nat)
  | group (b : Parts) (keys : Nat)

def Pending.input : Pending → Data
  | .leaf page tag arg _ => pendingLeaf page (.tagged tag [arg])
  | .child x _ => collapse x.1 x.2.toNat
  | .group b _ => b.result

structure Merge where
  p : Parent
  page : Bytes
  job : Pending

namespace Merge

def q (m : Merge) := m.p.number m.p.neighbor
def peer (m : Merge) := immutable m.q m.page
def peerView (m : Merge) (count : Nat) :=
  Data.fields [.page m.page, .word count, width m.p.c.keyWidth]

def request (m : Merge) :=
  Event.call Site.getPage [allocator m.p.c, num m.q, absent] (success m.peer)

def release (m : Merge) (out : Data) :=
  m.p.finalize out ++
    [Event.call Site.number [m.peer] (num m.q), released m.p.c m.q, m.p.close]

def run (m : Merge) (out : Data) (calls : List Event) :=
  Trace body_0 (m.p.source m.job.input) calls (success out)

def stage (m : Merge) :=
  match m.job with
  | .leaf page tag arg removed =>
    [(122, Data.tagged tag [arg]), (123, view m.p.c page),
     (135, .word (LeafEdit.count page - removed)), (141, .word m.p.neighbor),
     (152, m.peer), (166, view m.p.c m.page)]
  | .child x n =>
    [(378, num x.1), (379, .word x.2.toNat), (380, .word m.p.neighbor),
     (385, m.peer), (399, m.peerView n)]
  | .group b n =>
    [(566, b.childrenArg), (567, b.keysArg), (568, .word m.p.neighbor),
     (573, m.peer), (587, m.peerView n)]

def slot (m : Merge) :=
  match m.job with
  | .leaf .. => 231
  | .child .. => 414
  | .group .. => 602

def pc (m : Merge) :=
  match m.job with
  | .leaf .. => 116
  | .child .. => 209
  | .group .. => 306

def state (m : Merge) (i : Nat) :=
  m.p.initial ++ m.stage ++ [(m.slot, Data.range i m.p.n)]

def loop (m : Merge) (out : Data) (i : Nat) :=
  Run body_0 (success out) m.pc (Dispatch.pack (m.state i))

end Merge

def Merge.around (m : Merge) (calls : List Event) :=
  m.p.readNode m.p.neighbor ++ (calls ++ m.p.afterChild m.p.high)

def Merge.sweep (m : Merge) (calls : List Event) (out : Data) :=
  m.p.span 0 m.p.low ++ (m.around calls ++
    (m.p.span (m.p.high + 1) m.p.beyond ++ m.release out))

namespace Merge

def beginAt (m : Merge) :=
  match m.job with
  | .leaf .. => 126
  | .child .. => 219
  | .group .. => 316

def endAt (m : Merge) :=
  match m.job with
  | .leaf .. => 161
  | .child .. => 258
  | .group .. => 386

def visit (m : Merge) (out : Data) (pc : Nat) :=
  Run body_0 (success out) pc
    (Dispatch.pack (m.state (m.p.neighbor + 1)))

def builds (m : Merge) (calls : List Event) :=
  ∀ out es, m.visit out m.endAt es → m.visit out m.beginAt (calls ++ es)

end Merge

end TreeFlow.Repair
