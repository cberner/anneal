-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BatchInsertSpec
import LiftBuildSpec

namespace TreeFlow.Cascade
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget
open Rebuild (Grant)

structure Tip where
  a : Source
  right : Bool
  own : Bool
  found : Bool
  kv : Entry
  l : List Entry
  r : List Entry

namespace Tip

def x (t : Tip) : LeafCall.Slot := ⟨t.l.length, t.found, t.right, t.own⟩
def old (t : Tip) := Rebuild.source t.x t.kv t.l t.r
def rows (t : Tip) := Rebuild.update t.a t.l t.r

-- Search specifies the split into prefix, possible hit, and suffix.
-- Its answers concern the input rows. No accessor result is assumed.
structure Open (t : Tip) (d : Directory) (s : Store) : Prop where
  whereAt : d t.a.p = some (.leaf t.old)
  saved : s t.a.p = some t.a.page
  input : Input t.a.c t.a.k t.a.v
  pairs : Pairs t.old
  gap : LeafEdit.gap t.a.c t.l t.r t.a.k
  miss : t.found = false → t.kv = LeafCall.miss

def edit (t : Tip) :=
  if t.found then Op.replace t.l t.r t.kv.1 t.kv.2 t.a.v
  else Op.insert t.l t.r t.a.k t.a.v

def oldRetired (t : Tip) := Request.mk t.a.p .retire

def patch (t : Tip) (q : Page) :=
  Request.mk q (.patch t.a.p t.l t.r t.kv.1 t.kv.2 t.a.v)

def ordinary (t : Tip) := t.found = false → ¬LeafCall.large t.a

def rebuild (t : Tip) :=
  t.ordinary ∧ ¬t.x.CanEdit t.a ∧
    (t.found = true → t.kv.2.length ≠ t.a.v.length) ∧
    (t.found = false → ¬t.x.Append t.a)

noncomputable def left (t : Tip) := t.rows.take (Rebuild.cut t.rows)
noncomputable def rightRows (t : Tip) := t.rows.drop (Rebuild.cut t.rows)

-- Choose a path using the actual space, ownership and split tests.
-- Only allocations on that path require storage. The separator
-- interface must return a key of legal width and length.
inductive Choice (t : Tip) (d : Directory) : Result → List Request → Prop where
  | fast (start : t.ordinary) (ok : t.x.CanEdit t.a) :
    Choice t d (Rebuild.result t.x t.a.p none) [⟨t.a.p, t.edit⟩]
  | copy (hit : t.found = true) (no : ¬t.x.CanEdit t.a)
      (same : t.kv.2.length = t.a.v.length) (g : Grant)
      (space : LeafCall.CopyStorage t.a d g.p g.buf) :
    Choice t d (Rebuild.result t.x g.p none) [t.patch g.p, t.oldRetired]
  | large (miss : t.found = false) (early : LeafCall.large t.a) (g : Grant)
      (space : LeafCall.Alloc t.a d g.p g.buf) (k : Bytes) (key : Key t.a.c k) :
    Choice t d (LeafCall.double t.a g.p k (decide (t.l.length = 0)))
      [singleton g.p g.buf t.a.k t.a.v]
  | append (miss : t.found = false) (start : t.ordinary) (no : ¬t.x.CanEdit t.a)
      (edge : t.x.Append t.a) (g : Grant) (space : LeafCall.Alloc t.a d g.p g.buf)
      (k : Bytes) (key : Key t.a.c k) :
    Choice t d (LeafCall.double t.a g.p k false) [singleton g.p g.buf t.a.k t.a.v]
  | single (build : t.rebuild) (small : ¬Rebuild.divide t.a.c t.rows)
      (g : Grant) (space : g.Fits t.a.c d t.rows) :
    Choice t d (Rebuild.result t.x g.p none) [g.make t.rows, t.oldRetired]
  | both (build : t.rebuild) (split : Rebuild.divide t.a.c t.rows)
      (g h : Grant) (first : g.Fits t.a.c d t.left)
      (second : h.Fits t.a.c (PageLog.advance d (g.make t.left)) t.rightRows)
      (k : Bytes) (key : Key t.a.c k) :
    Choice t d (Rebuild.result t.x g.p (some (k, h.p, stale)))
      [g.make t.left, h.make t.rightRows, t.oldRetired]

end Tip

end TreeFlow.Cascade

namespace TreeFlow.Cascade
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget
open Rebuild (Grant)

def Held (d : Directory) (p : Page) := ∃ nd, d p = some nd

def Protect (d : Directory) (rs : List Request) (ids : List Page) :=
  ∀ p nd, d p = some nd → p ∉ ids → Untouched rs p

-- Both returned roots must be available to the caller, even after
-- releasing the old generation. A promoted key comes either from a
-- leaf separator policy or from the actual middle branch slot.
def Rooted (c : Config) (d : Directory) (r : Result) :=
  Held d r.left.1 ∧
    ∀ k y, r.sibling = some (k, y) → Key c k ∧ Held d y.1

def Checked (a : Source) (d : Directory) (s : Store) (r : Result)
    (rs : List Request) (ids : List Page) :=
  Verified a.c d s rs ∧ Protect d rs ids ∧ Rooted a.c (final d rs) r

-- A successful in-place hit leaves the old key bytes in the leaf.
-- A later builder can still accept every row on that page.
def Tip.Retains (t : Tip) :=
  t.found = true → t.x.CanEdit t.a →
    Pairs (t.l ++ (t.kv.1, t.a.v) :: t.r) ∧
      (t.kv.1.length ≤ fieldLimit → StoredRow t.a.c t.kv.1 t.a.v)

def Tip.Proved (t : Tip) (d : Directory) (s : Store) (r : Result)
    (rs : List Request) :=
  Checked t.a d s r rs [t.a.p] ∧ t.Retains ∧ r.old = t.x.prev ∧
    LeafCall.Safe t.a t.old ∧ t.x.i ≤ LeafCall.n t.a ∧
    (t.found = true → t.x.i < LeafCall.n t.a) ∧
    ∃ es, LeafCall.Call t.a t.right es r

def LeafLaw : Prop :=
  ∀ (t : Tip) d s r rs, Supported t.a.c → Disjoint d → Present t.a.c s d →
    t.Open d s → t.Choice d r rs → t.Proved d s r rs

end TreeFlow.Cascade
