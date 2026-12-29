-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicCallerSpec

namespace Update.Machine.Caller
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type}

-- Only prefixes starting from this actual query are in scope. In
-- particular a service cannot make an arbitrary frame reachable.
inductive Past (e : Engine σ) (h : Service σ) (start : σ) : σ → Prop where
  | first : Past e h start start
  | step {x y} : Past e h start x → Next e h x y → Past e h start y

-- This is a constraint on any observed successor. Existence will
-- follow from the invocation, including on the nested return path.
def Moves (e : Engine σ) (h : Service σ) (x : σ) (rule : σ → Prop) :=
  (∀ out, e.tick x = .done (.returned out) → False) ∧
  ∀ y, Next e h x y → rule y

def Stays (e : Engine σ) (h : Service σ) (x : σ) :=
  Moves e h x fun y => e.depth x ≤ e.depth y

def Position (e : Engine σ) (id pc i len : Nat) (x : σ) :=
  Here e id pc i x ∧ ∃ f b bb, e.active x = some f ∧
    activeFrameBody e.program f = some b ∧ b.basicBlocks[pc]? = some bb ∧
    bb.statements.length = len

-- A return ends the whole invocation at depth one. A step can pop
-- at most one frame. Within a block, statements preserve the stack
-- depth and advance by one. No exit, path or child answer is given.
structure Shape (e : Engine σ) (h : Service σ) (start : σ) : Prop where
  endOfRun : ∀ x out, Past e h start x →
    e.tick x = .done (.returned out) → e.depth x = 1
  pop : ∀ x y, Past e h start x → Next e h x y → e.depth x ≤ e.depth y + 1
  block : ∀ id pc x, Past e h start x → Here e id pc 0 x →
    ∃ len, Position e id pc 0 len x
  statement : ∀ id pc i len x, Past e h start x →
    Position e id pc i len x → i < len →
    Moves e h x fun y => e.tick x = .step y ∧ e.depth y = e.depth x ∧
      Position e id pc (i + 1) len y

-- Inspect the heights on the same steps as execute. The result
-- is meaningful only alongside a successful execution. That execution
-- already checks each external target and continuation.
noncomputable def levels (e : Engine σ) (reply : Handler σ) : Nat → σ → Bool
  | 0, _ => false
  | n+1, x =>
    match e.tick x with
    | .done (.returned _) => Nat.beq (e.depth x) 1
    | .step y => decide (e.depth x ≤ e.depth y + 1) && levels e reply n y
    | .fault .unsupported =>
      match reply x with
      | some (_, y) => decide (e.depth x ≤ e.depth y + 1) && levels e reply n y
      | none => false
    | _ => false

noncomputable def heights (e : Engine σ) (reply : Handler σ)
    (input : Query) (fuel : Nat) :=
  match e.boot input with
  | .error _ => false
  | .ok x => levels e reply fuel x

-- Every successful execution passes the depth check. Its shape
-- also identifies statement positions on every reachable prefix.
def DepthLaw (e : Engine σ) :=
  ∀ reply n x out, execute e reply n x = some out →
    levels e reply n x = true ∧ Shape e (serve e reply) x

end Update.Machine.Caller
