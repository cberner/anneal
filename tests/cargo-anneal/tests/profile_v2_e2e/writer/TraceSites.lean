-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TraceCuts

namespace Update.Descent.Client
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

variable {τ : Type}

-- Record the actual stack on the publishing edge. A return window
-- alone cannot distinguish a caller's write from a child's write
-- or two different calls of the same helper.
abbrev CallStack := List (Nat × Nat × Nat)
abbrev Posting := CallStack × List Request

def publication (a : Adapter State τ) (edge : State × State) : Option Posting :=
  match a.published edge with
  | [] => none
  | r :: rs =>
    some (edge.1.frames.map (fun f => (f.defId, f.blockIdx, f.stmtIdx)), r :: rs)

structure Journal where
  ledger : Ledger
  sites : List Posting

def Journal.start : Journal := ⟨Ledger.start, []⟩

def monitor (fixed : Bool) (e : Engine State) (a : Adapter State τ)
    (j : Journal) (edge : State × State) : Journal :=
  ⟨record fixed e a j.ledger edge, match publication a edge with
    | none => j.sites
    | some entry => j.sites ++ [entry]⟩

variable {w : EditCheck.Worker State} {a : Adapter State τ}
    {x y : State} {j : Journal} {sites other : List Posting}

def Issued (w : EditCheck.Worker State) (a : Adapter State τ)
    (x y : State) (sites : List Posting) :=
  ∃ path, w.t.trail (w.t.e.depth x) w.fuel x = some (y, path) ∧
    path.filterMap (publication a) = sites

theorem Issued.unique (left : Issued w a x y sites)
    (right : Issued w a x y other) : sites = other := by
  obtain ⟨p, visit, rfl⟩ := left
  obtain ⟨q, same, rfl⟩ := right
  rw [visit] at same
  cases same
  rfl

private theorem collect {e : Engine State} {fixed : Bool}
    (path : List (State × State)) (start : Journal) :
    let z := path.foldl (monitor fixed e a) start
    z.ledger = path.foldl (record fixed e a) start.ledger ∧
      z.sites = start.sites ++ path.filterMap (publication a) := by
  induction path generalizing start with
  | nil => exact ⟨rfl, (List.append_nil _).symm⟩
  | cons edge tail ih =>
    obtain ⟨seen, writes⟩ := ih (monitor fixed e a start edge)
    refine ⟨seen, ?_⟩
    rw [List.foldl_cons, writes, List.filterMap_cons]
    cases tag : publication a edge with
    | none => simp only [monitor, tag]
    | some entry =>
      simp only [monitor, tag, List.append_assoc, List.cons_append, List.nil_append]

theorem projections
    (seen : CallPause.Observed w (monitor w.t.fixed w.t.e a)
      x y Journal.start j) :
    CallPause.Observed w (record w.t.fixed w.t.e a)
      x y Ledger.start j.ledger ∧ Issued w a x y j.sites := by
  obtain ⟨p, visit, order, rfl⟩ := seen
  obtain ⟨same, writes⟩ := collect (fixed := w.t.fixed) (e := w.t.e)
    (a := a) p Journal.start
  exact ⟨⟨_, visit, order, same.symm⟩, _, visit, writes.symm⟩

end Update.Descent.Client
