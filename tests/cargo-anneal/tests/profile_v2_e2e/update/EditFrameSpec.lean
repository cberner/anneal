-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditStepsSpec

namespace EditCheck
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Update Update.Machine

variable {σ : Type} {e : Engine σ} {s : σ} {xs : List Data}
  {a : Layout σ} {id : Nat}

-- Inspect the callee encoded in this terminator as well as the
-- arguments decoded from its operands.
def callMatches (accept : Nat → Bool) (raw : Nat) (seen expected : List Data) :=
  accept raw && compare seen expected

noncomputable def argumentsAt (e : Engine σ) (a : Layout σ)
    (s : σ) (accept : Nat → Bool) (xs : List Data) :=
  match e.active s with
  | some f =>
    match f.sysrootOp?, activeFrameBody e.program f with
    | none, some b =>
      match b.basicBlocks[f.blockIdx]? with
      | some bb =>
        match bb.terminator with
        | .call raw ops _ (some _) .unreachable =>
          match a.args s ops with
          | some ys => Nat.beq f.stmtIdx bb.statements.length && callMatches accept raw ys xs
          | none => false
        | _ => false
      | none => false
    | _, _ => false
  | none => false

noncomputable def returnedAt (e : Engine σ) (id : Nat) (s : σ) :=
  match e.active s with
  | some f =>
    match f.sysrootOp?, activeFrameBody e.program f with
    | none, some b =>
      match b.basicBlocks[f.blockIdx]? with
      | some bb =>
        match bb.terminator with
        | .return_ =>
          Nat.beq f.defId id && Nat.beq f.stmtIdx bb.statements.length
        | _ => false
      | none => false
    | _, _ => false
  | none => false

-- Read the internal operands and locals from the actual states.
-- Recover both finisher logs from those same steps.
-- The service supplies the number of physical publications seen
-- in each state and in the final caller memory. An absent counter
-- denotes a transaction with no publications.
structure Case (σ : Type) where
  e : Engine σ
  id : Nat
  fixed : Bool
  c : Config
  q : Query
  f : Stub σ
  pages : Memory.Pages
  publication : Option ((σ → Nat) × (CallerMemory → Nat))
  writes : List PageLog.Request

namespace Case

def posted (t : Case σ) (s : σ) :=
  (t.publication.map fun p => p.1 s).getD 0

def saved (t : Case σ) (m : CallerMemory) :=
  (t.publication.map fun p => p.2 m).getD 0

noncomputable def accountWith {τ : Type} (t : Case σ) (store : Nat → τ)
    (publish : σ × σ → List PageLog.Request) : Adapter σ τ :=
  ⟨⟨fun _ _ => none, fun _ => none, fun _ _ => none, fun _ => none,
      fun _ _ => none, fun _ => none⟩, serve t.e t.f,
    fun z => ∃ y, t.e.tick z = .step y ∧ t.e.depth y < t.e.depth z,
    publish, fun x => store (t.posted x), fun cm => store (t.saved cm)⟩

noncomputable def viewWith {τ : Type} (t : Case σ) (store : Nat → τ)
    (publish : σ × σ → List PageLog.Request) :=
  Memory.view t.e t.id t.c t.fixed (t.accountWith store publish) t.pages t.q t.writes

noncomputable def visible (t : Case σ) (z : σ) :=
  match t.publication with
  | none => 0
  | some _ => (t.viewWith (fun x => x) (fun _ => [])).state z

noncomputable def view (t : Case σ) :=
  t.viewWith (fun _ => ()) (fun _ => [])

def mayExit (t : Case σ) (x : σ) :=
  match t.e.tick x with
  | .done (.returned _) => Nat.beq (t.e.depth x) 1 && !(Memory.first t.e t.id x)
  | .step y => !(Nat.beq (t.e.depth x) 1) && decide (t.e.depth y < t.e.depth x)
  | _ => false

end Case

structure Reply (σ : Type) where
  exit : σ
  data : Data
  root : Data

noncomputable def finish (t : Case σ) (id : Nat) (z : σ) (v root : Data) :=
  if returnedAt t.e id z && t.mayExit z &&
      matchesData (t.view.abi.reg z 0) v &&
      matchesData (t.view.abi.cell z) root then
    some (Reply.mk z v root)
  else none

end EditCheck
