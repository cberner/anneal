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

-- The terminal edge is either the service reply itself or a pop.
-- For a nested run inspect the caller site and child return link
-- immediately before that pop. No check reads the state after it.
noncomputable def callback (e : Engine σ) (id dst j : Nat) (z : σ)
    (path : List (σ × σ)) : Bool :=
  match e.active z, path with
  | some f, _ :: more =>
    match f.sysrootOp?, activeFrameBody e.program f with
    | none, some b =>
      match b.basicBlocks[f.blockIdx]? with
      | some bb =>
        match bb.terminator with
        | .call raw _ ⟨out, []⟩ (some next) .unreachable =>
          Nat.beq f.defId id && Nat.beq f.stmtIdx bb.statements.length &&
            Nat.beq out dst && Nat.beq next j &&
            match more.getLast? with
            | none => true
            | some (x, _) => returnedAt e raw x && Caller.parked e id f.blockIdx dst j x
        | _ => false
      | none => false
    | _, _ => false
  | _, _ => false

-- A destructor is either a MIR drop in this frame or a service
-- call consuming the owner. Neither case reads the resume state.
noncomputable def release (e : Engine σ) (id j : Nat) (z : σ)
    (path : List (σ × σ)) : Bool :=
  match e.active z with
  | some f =>
    match f.sysrootOp?, activeFrameBody e.program f with
    | none, some b =>
      match b.basicBlocks[f.blockIdx]? with
      | some bb =>
        match bb.terminator with
        | .drop _ next .unreachable =>
          Nat.beq f.defId id && Nat.beq f.stmtIdx bb.statements.length &&
            Nat.beq next j
        | .call _ _ ⟨dst, []⟩ _ _ => callback e id dst j z path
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
  source : Caller.FrameSource

namespace Case

-- The observed route checks each successor at the next block and
-- reads the constructor result from the caller. The installed route
-- also checks the evidence used to derive those facts from the MIR.
-- Worker.Law covers both routes with the same conclusion.
def control (t : Case σ) (evidence : Bool) :=
  match t.source with
  | .observed => true
  | .installed => evidence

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

-- Keep the physical transitions. Use them for both the transaction
-- and the constructor logs, never separate paths for each.
noncomputable def trail (w : Case σ) (d : Nat) :
    Nat → σ → Option (σ × List (σ × σ))
  | 0, _ => none
  | n + 1, x =>
    match EditCheck.proceed w.e w.f x with
    | none => none
    | some y =>
      if Nat.beq (w.e.depth y) d then some (y, [(x, y)])
      else if d < w.e.depth y then
        match trail w d n y with
        | some (z, path) => some (z, (x, y) :: path)
        | none => none
      else none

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
