-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ChargesSpec
import DescentWorker
import DescentEvents

namespace Update.Descent.Client
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
open Public Machine.Caller
open Machine.Publications (Arrived)
variable {fixed : Bool} {k : Bytes} {d : Subcall}
variable {e : Engine σ} {a : Adapter σ τ} {db : Direct.Backend τ}
    {c : Config} {id : Nat} {b : Direct.Instance} {init : Regs}
    {q : Schedule} {input : σ → Prop} {pc : Nat} {s : Regs}
    {es : List Event} {ds : List Data} {x : σ}
    {m : Call.Method} {before : τ} {pages : Memory.Pages}
    {reply : Handler σ} {query : Query}

-- The client considers the worker's actual recursive segments,
-- including every nested return. No returns are required from
-- other operations such as loading a page or writing a new root.
def OnRecursive (c : Config) (e : Engine σ) (a : Adapter σ τ) (id : Nat)
    (b : Direct.Instance) (init : Regs) (q : Schedule) (input : σ → Prop)
    (condition : σ → Nat → σ → List (σ × σ) → Prop) :=
  ∀ pc s f xs v es ds x t dst j z y path,
    Arrived e a c id b init q input pc s (.call f xs v :: es) ds x →
    Direct.step b.code pc s = some (t, .call f xs dst j) → recursive f = true →
    Lead e id pc 0 x z → Segment e a.service (e.depth z) z y path →
    condition z dst y path

def Witness (fixed : Bool) (c : Config) (k : Bytes) (d : Subcall)
    (e : Engine σ) (a : Adapter σ τ) (id : Nat) (b : Direct.Instance)
    (init : Regs) (q : Schedule) (input : σ → Prop) :=
  OnRecursive c e a id b init q input fun _ dst y path =>
    Charges.Observed fixed c k e a d path dst y

theorem enhance (law : Charges.Law fixed c k d)
    (h : Publications.Worker e a db c id b init q input)
    (seen : Witness fixed c k d e a id b init q input) :
    Worker fixed k d e a db c id b init q input := by
  refine ⟨?_, h.close⟩
  intro pc s es ds x t op j u tail rest z reached step take lead
  obtain ⟨stays, all⟩ := h.advance _ _ _ _ _ _ _ _ _ _ _ _ reached step take lead
  refine ⟨stays, ?_⟩
  intro y path segment
  obtain ⟨received, eq, pays, paid, next⟩ := all _ _ segment
  refine ⟨?_, eq, pays, next⟩
  cases take with
  | jump | check | drop | finish => exact ⟨received, paid⟩
  | @call f xs dst j v es ds =>
    cases test : recursive f with
    | false =>
      simp only [Checked, test, Bool.false_eq_true, ite_false]
      exact ⟨received, paid⟩
    | true =>
      rw [Checked, test]
      have sample := seen _ _ _ _ _ _ _ _ _ _ _ _ _ _
        reached step test lead segment
      exact ⟨received.1, law.2 σ τ e a path dst y sample⟩

def Audit (k : Bytes) (d : Subcall) (e : Engine σ) (id : Nat) (m : Call.Method)
    (b : Direct.Instance) (init : Regs) (q : Schedule) (a : Adapter σ τ)
    (pages : Memory.Pages) (reply : Handler σ) (query : Query) :=
  ∀ x, e.boot query = .ok x →
    let adapter := Memory.view e id m.config m.fixed
      { a with service := serve e reply } pages query q.requests
    let inner := CalledFrom e adapter id m m.outer (fun y => y = x)
    let worker := CalledFrom e adapter m.outer.target m m.inner inner
    Witness m.fixed m.config k d e adapter m.inner.target b init q worker

theorem verified (law : Charges.Law m.fixed m.config k d)
    (h : Publications.Aligned e id m b init db before q a pages reply query)
    (extra : Audit k d e id m b init q a pages reply query) :
    Aligned k d e id m b init db before q a pages reply query := by
  unfold Publications.Aligned at h
  unfold Aligned
  cases start : e.boot query with
  | error _ => rw [start] at h; exact h
  | ok x =>
    rw [start] at h
    obtain ⟨state, owner, args, root, outer, inner, work⟩ := h
    exact ⟨state, owner, args, root, outer, inner, enhance law work (extra x start)⟩

theorem quiet (noCalls : q.events.filterMap selected = []) :
    Audit k d e id m b init q a pages reply query := by
  intro x boot adapter inner work pc s f xs v es ds x t dst j z y path reached step test _ _
  have mem := member (remains reached (List.Mem.head _)) test
  rw [noCalls] at mem
  cases mem

end Update.Descent.Client
