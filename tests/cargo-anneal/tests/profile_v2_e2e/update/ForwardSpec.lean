-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineMapSpec

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog

-- The public caller supplies a query and an initialized state.
-- Keep the transaction image, including a private writable page,
-- distinct from the physical cache until the guard is released.
structure Adapter (σ τ : Type) where
  abi : Layout σ
  service : Service σ
  validExit : σ → Prop
  published : σ × σ → List Request
  state : σ → τ
  held : CallerMemory → τ

variable {σ τ : Type}

-- This condition covers all states, including unreachable ones.
-- It includes ordinary steps and all allowed service replies.
def Determinate (e : Engine σ) (service : Service σ) :=
  (∀ x y z, Next e service x y → Next e service x z → y = z) ∧
  ∀ x out y, e.tick x = .done (.returned out) → Next e service x y → False

-- Reach the return instruction without already popping this frame.
inductive Span (e : Engine σ) (service : Service σ) (depth : Nat) :
    σ → σ → Prop where
  | nil {x} : Span e service depth x x
  | cons {x y z} : Next e service x y → depth ≤ e.depth y →
    Span e service depth y z → Span e service depth x z

-- Execute just the statements in the active block, starting at slot
-- zero. Selecting the next block or entering a helper is separate.
inductive Lead (e : Engine σ) (id pc : Nat) : Nat → σ → σ → Prop where
  | stop {i x f b block} : Here e id pc i x → e.active x = some f →
    activeFrameBody e.program f = some b → b.basicBlocks[pc]? = some block →
    block.statements.length = i → Lead e id pc i x x
  | more {i x y z} : Here e id pc i x → e.tick x = .step y →
    e.depth x = e.depth y → Lead e id pc (i + 1) y z → Lead e id pc i x z

def ReturnsAt (e : Engine σ) (id : Nat) (x : σ) :=
  ∃ f b block, e.active x = some f ∧ f.sysrootOp? = none ∧ f.defId = id ∧
    activeFrameBody e.program f = some b ∧
    b.basicBlocks[f.blockIdx]? = some block ∧
    f.stmtIdx = block.statements.length ∧ block.terminator = .return_

def AtExit (e : Engine σ) (a : Adapter σ τ) (id : Nat)
    (x z : σ) (value : Data) (cell : Option Data) :=
  Span e a.service (e.depth x) x z ∧ e.depth z = e.depth x ∧
  ReturnsAt e id z ∧ a.validExit z ∧ a.abi.reg z 0 = some value ∧ a.abi.cell z = cell

-- Account for every transition in the supplied segment, including
-- ordinary steps. With an empty publication list Direct.Run requires
-- identical private states. Passive calls and statement sequences
-- outside these segments are compared at their endpoints.
def Pays (a : Adapter σ τ) (db : Direct.Backend τ) (c : Config)
    (path : List (σ × σ)) :=
  ∀ t, t ∈ path →
    Direct.Run db c (a.state t.1) (a.published t) (a.state t.2)

-- A schedule contains callback inputs and replies, never the proposed
-- public result. A finish callback may write the root. Its full replay
-- and its shorter trace up to the store are decoded from the same
-- transitions. The remainder of the schedule tracks the page service.
structure Schedule where
  events : List Event
  drops : List Data
  finish : List Event
  effect : Option Data
  subtree : List Request
  root : List Request

def Schedule.requests (q : Schedule) := q.subtree ++ q.root

-- The descent publishes the recursive changes. The leaf builder on
-- first insertion, the root builder on a split, or the finish call
-- on deletion may separately publish a new root page. Inspectors,
-- constructors of handles and drops cannot pay for a missing write.
def Schedule.due (q : Schedule) : Direct.Transfer → List Request
  | .call id _ _ _ =>
    if Nat.beq id Site.descendInsert || Nat.beq id Site.descendDelete then q.subtree
    else if Nat.beq id Site.buildLeaf || Nat.beq id Site.buildBranch then q.root
    else []
  | .finish .. => q.root
  | _ => []

-- Decode the actual return and its caller memory, as for the converse.
def Adapter.result (a : Adapter σ τ) (out : Out) : Result :=
  ⟨out, a.abi.payload out.callerMem, a.abi.header out.callerMem⟩

end Update.Machine
