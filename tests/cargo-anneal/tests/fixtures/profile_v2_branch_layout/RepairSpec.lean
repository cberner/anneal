-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LiftBuildSpec
import RedirectSpec

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

structure Parent where
  a : Branch
  i : Nat

namespace Parent

def c (p : Parent) := p.a.c
def n (p : Parent) := p.a.ps.length
def parent (p : Parent) := p.a.p
def source (p : Parent) (arg : Data) :=
  [helper p.c, p.a.old, .word p.i, arg]

def openParent (p : Parent) :=
  [p.a.readNumber, Event.call Site.keyWidth [] (width p.c.keyWidth), p.a.openPage,
    p.a.count, .call Site.keyWidth [] (width p.c.keyWidth), Branch.create p.c p.n]

def finalize (p : Parent) (out : Data) :=
  [Event.call Site.pageSize [allocator p.c] (.word p.c.pageSize),
   .call Site.finalize [branchBuilder, .word p.c.pageSize] (success out)]

def close (p : Parent) := released p.c p.a.p

def initial (p : Parent) :=
  [(1, helper p.c), (2, p.a.old), (3, .word p.i),
    (5, num p.a.p), (32, p.a.rd), (36, branchBuilder)]

def Live (p : Parent) (d : Directory) (s : Store) :=
  Supported p.c ∧ Disjoint d ∧ Present p.c s d ∧
    d p.parent = some (.branch p.a.ps p.a.ks) ∧ s p.parent = some p.a.page ∧
    p.i < p.n ∧ Keys p.a.ks

def Valid (p : Parent) :=
  p.a.Access ∧ p.i < p.n ∧ 2 ≤ p.n ∧ p.n = p.a.ks.length + 1 ∧
    p.a.ks.length ≤ 65535 ∧ childrenValid p.a.ps ∧
    ∀ k, k ∈ p.a.ks → Key p.c k

end Parent

def updated (r : Redirect) (own : Bool) :=
  let p : Parent := ⟨r.a, r.i⟩
  let call := Event.call Site.redirect r.args (success (r.answer own))
  Trace body_0 (p.source (subtree r.child))
    ([p.a.readNumber, call] ++ if r.copied own then [p.close] else [])
    (success (subtree (r.returned own)))

def Redirected : Prop :=
  ∀ (r : Redirect) d s own old, Supported r.a.c → Disjoint d → Present r.a.c s d →
    d r.a.p = some (.branch r.a.ps r.a.ks) → s r.a.p = some r.a.page →
    r.a.ps[r.i]? = some r.before → r.child.valid →
    (r.copied own = true →
      Storage r.a.c d r.q old (BranchBuild.size r.a.c.keyWidth r.a.ks)) →
    updated r own ∧ r.Call own ∧
      Verified r.a.c d s (r.requests own old ++
        if r.copied own then [⟨r.a.p, .retire⟩] else [])

-- Retire the parent after finalization. Before that step a single
-- child returns its existing checksum, a small builder returns its
-- vectors, and a complete builder must write a new readable page.
def Finalized (c : Config) (b : Parts) :=
  Parts.Fits c b ∧
  (b.keys = [] → ∃ x, b.nodes = [x] ∧ Finish.Promote x c.pageSize) ∧
  (b.keys ≠ [] → b.size c < 2 ^ 63 ∧
    (Parts.Under c b → Finish.PartialResult b c) ∧
    (Nat.div c.pageSize 3 ≤ b.size c → ∀ q, Finish.FullResult b c q) ∧
    ∀ d s (g : Rebuild.Grant), Disjoint d → Present c s d →
      Lift.storage c d g b.keys → Lift.Keep c d s [Lift.single b g])

def FinalizeLaw : Prop :=
  ∀ c b, Supported c → Parts.Fits c b → Finalized c b

end TreeFlow.Repair
