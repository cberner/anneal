-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DescentSpec
import Init.Data.List.Lemmas

namespace Update.Descent
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}

-- The task is fixed once, independently of the interpreter, the
-- concrete adapter and all the steps and outputs of the caller.
def Derived (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (db : Direct.Backend τ) (s : Table.Snapshot τ) (f : Feed.Supply)
    (k : Bytes) (value : Option Bytes) (q : Schedule) :=
  ∃ task, BoundTo fixed c cmp pick db s f k value task ∧ Explains fixed c k q task

def selected : Event → Option (Nat × Data)
  | .call id _ v => if recursive id then some (id, v) else none
  | _ => none

variable {fixed : Bool} {c : Config} {k : Bytes} {q : Schedule} {d : Subcall}

-- Use just the membership direction. The general filterMap
-- equivalence also pulls function extensionality into the receipt.
theorem member {id : Nat} {xs : List Data} {v : Data} {events : List Event}
    (ev : Event.call id xs v ∈ events) (ok : recursive id = true) :
    (id, v) ∈ events.filterMap selected := by
  induction ev with
  | head =>
    rw [List.filterMap_cons, selected, ok]
    exact .head _
  | tail x _ ih =>
    rw [List.filterMap_cons]
    cases selected x with
    | none => exact ih
    | some y => exact .tail _ ih

private theorem quiet (h : q.events.filterMap selected = []) :
    Explains fixed c k q .idle := by
  intro id xs v ev ok
  have mem := member ev ok
  rw [h] at mem
  cases mem

theorem sole {id : Nat} {v : Data}
    (h : q.events.filterMap selected = [(id, v)])
    (site : d.site = some id)
    (ran : ∃ ys, d.Runs fixed c k ys q.subtree)
    (all : ∀ ys rs, d.Runs fixed c k ys rs → ys.head? = some v ∧ rs = q.subtree) :
    Explains fixed c k q d := by
  intro i xs w ev ok
  have mem := member ev ok
  rw [h, List.mem_singleton] at mem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj mem
  exact ⟨site, ran, all⟩

theorem idle : Explains fixed c k Plan.idle.q .idle := quiet rfl

theorem spawn (p : Page) (buf v : Bytes) :
    Explains fixed c k (Plan.spawn c p buf k v).q .idle := quiet rfl

theorem insertEvent (n : Nat) (w : Direct.Reads.Path) (g : Rebuild.Grant) :
    (Plan.insert n w g).q.events.filterMap selected =
      [(Site.descendInsert, success (Call.response w (Call.slotValue w)).arg)] := by
  dsimp only [Plan.insert, Direct.topCalls]
  cases (Call.response w (Call.slotValue w)).sibling with
  | none => rfl
  | some x =>
    obtain ⟨k, y⟩ := x
    rfl

end Update.Descent
