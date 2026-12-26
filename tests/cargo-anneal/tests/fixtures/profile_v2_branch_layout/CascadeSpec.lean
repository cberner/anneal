-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CascadeStepSpec
import SearchPathSpec

namespace TreeFlow.Cascade
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget
open Rebuild (Grant)

def retire (l : Lift.Layer) := Request.mk l.p .retire

-- The promoted separator comes from the middle of the branch's own
-- builder input. The split proof establishes this index is present.
def middle (b : Lift.Add) := (b.parts.keys[Lift.mid b.parts]?).getD []

inductive Refit (b : Lift.Add) (d : Directory) : Result → List Request → Prop where
  | single (small : ¬b.split) (g : Grant)
      (space : Lift.storage b.l.c d g b.parts.keys) :
    Refit b d (Lift.forward b.r (g.p, stale) none)
      [Lift.single b.parts g, retire b.l]
  | split (large : b.split) (g h : Grant)
      (first : Lift.storage b.l.c d g (Lift.leftKeys b.parts))
      (second : Lift.storage b.l.c (PageLog.advance d (Lift.left b.parts g))
        h (Lift.rightKeys b.parts)) :
    Refit b d (Lift.forward b.r (g.p, stale) (some (middle b, h.p, stale)))
      [Lift.left b.parts g, Lift.right b.parts h, retire b.l]

-- A changed child without a sibling uses the parent's ownership bit.
-- A split contributes both child pointers and the returned separator.
inductive Return (l : Lift.Layer) (r : Result) (d : Directory) :
    Result → List Request → Prop where
  | same (no : r.sibling = none) (eq : l.Same r) :
    Return l r d (Lift.forward r l.root none) []
  | inplace (no : r.sibling = none) (ne : ¬l.Same r) :
    Return l r d (Lift.forward r (l.p, stale) none) [⟨l.p, Lift.edit l r⟩]
  | clone (no : r.sibling = none) (ne : ¬l.Same r)
      (g : Grant) (space : Lift.Copy l d g.p g.buf) :
    Return l r d (Lift.forward r (g.p, stale) none) (Lift.copiedSteps l r g.p)
  | rebuild (k : Bytes) (y : Child) (yes : r.sibling = some (k, y))
      {u : Result} {ts : List Request} (fit : Refit ⟨l, r, k, y⟩ d u ts) :
    Return l r d u ts

def Rejoined (l : Lift.Layer) (r : Result) (d : Directory) (s : Store)
    (u : Result) (ts : List Request) :=
  Checked l.parent d s u ts [l.p] ∧ Lift.Visited l ∧
    u.old = r.old ∧ u.inserted = r.inserted ∧ ∃ es, l.called r es u

def LayerLaw : Prop :=
  ∀ l r d s u ts, Lift.Base l d s → Keys l.a.ks → Rooted l.c d r →
    Return l r d u ts → Rejoined l r d s u ts

end TreeFlow.Cascade

namespace TreeFlow.Cascade
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget
open Rebuild (Grant)

-- The plan records search answers, ownership decisions and actual
-- allocations. It has no premise about bytes produced during recursion.
-- Structural separation of a path is independent of the store effects.
structure Parent (l : Lift.Layer) (d : Directory) (s : Store) : Prop where
  whereAt : d l.p = some (.branch l.a.ps l.a.ks)
  saved : s l.p = some l.a.page
  child : l.a.ps[l.i]? = some l.child
  keys : Keys l.a.ks

inductive Plan (d : Directory) (s : Store) :
    Source → Bool → Result → List Request → List Page → Prop where
  | tip (t : Tip) {r rs} (base : t.Open d s) (choice : t.Choice d r rs) :
    Plan d s t.a t.right r rs [t.a.p]
  | step (l : Lift.Layer) {r rs ids u ts}
      (openPage : Parent l d s)
      (lower : Plan d s l.childSource l.rightmost r rs ids)
      (outside : l.p ∉ ids)
      (action : Return l r (final d rs) u ts) :
    Plan d s l.parent l.right u (rs ++ ts) (l.p :: ids)

-- Each recursive call returns exactly the tuple received at its
-- caller's descendInsert. The same directory and store supply all
-- descent reads. Each return operates on the store left by its child.
inductive Traversed (d : Directory) (s : Store) :
    Source → Bool → Result → List Request → List Page → Prop where
  | tip (t : Tip) {r rs} (base : t.Open d s) (proved : t.Proved d s r rs) :
    Traversed d s t.a t.right r rs [t.a.p]
  | step (l : Lift.Layer) {r rs ids u ts db}
      (openPage : Parent l d s)
      (lower : Traversed d s l.childSource l.rightmost r rs ids)
      (same : Untouched rs l.p)
      (ran : PageLog.execute l.c s rs = some db)
      (upper : Rejoined l r (final d rs) db u ts) :
    Traversed d s l.parent l.right u (rs ++ ts) (l.p :: ids)

def PathLaw : Prop :=
  ∀ d s a right r rs ids, Supported a.c → Disjoint d → Present a.c s d →
    Plan d s a right r rs ids →
    Checked a d s r rs ids ∧ Traversed d s a right r rs ids

end TreeFlow.Cascade

namespace TreeFlow.Cascade
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget
open Rebuild (Grant)

-- A successful top-level insert installs the left result directly
-- unless it has a sibling. Only that case allocates a new branch root.
inductive Root (c : Config) (r : Result) (d : Directory) :
    Child → List Request → Prop where
  | keep (done : r.sibling = none) : Root c r d r.left []
  | grow (k : Bytes) (y : Child) (both : r.sibling = some (k, y)) (g : Grant)
      (space : Storage c d g.p g.buf ((fork r.left k y).size c)) :
    Root c r d (g.p, stale) [⟨g.p, (fork r.left k y).build g.buf⟩]

-- Recursive calls omit the tree length. The top-level root cell
-- supplies it. A replacement preserves the count through all returns.
def Installed (d : Directory) (s : Store) (a : Source) (n : Nat) (r : Result)
    (x : Child) (rs : List Request) (ids : List Page) :=
  Verified a.c d s rs ∧ Protect d rs ids ∧ Held (final d rs) x.1 ∧
    r.length n < 2 ^ 64 ∧ Grow.next { a with n := n } r x.1 ∧
    Driver.Insert a.c a.k a.v r.saved r.inserted

def InsertLaw : Prop :=
  ∀ d s a n r rs ids x ts, Supported a.c → Disjoint d → Present a.c s d →
    Counted d n → Plan d s a true r rs ids →
    Root a.c r (final d rs) x ts →
    Traversed d s a true r rs ids ∧ Installed d s a n r x (rs ++ ts) ids

def EmptyLaw : Prop :=
  ∀ c d s q buf k v, Supported c → Disjoint d → Present c s d → Input c k v →
    Storage c d q buf (leafSize c [(k, v)]) →
    let rs := [singleton q buf k v]
    Verified c d s rs ∧ Protect d rs [] ∧ Held (final d rs) q ∧
      first c q k v (Grow.written c buf k v) ∧ Driver.Insert c k v absent (guard 0)

def Law : Prop := EmptyLaw ∧ InsertLaw

end TreeFlow.Cascade
