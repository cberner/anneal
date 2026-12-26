-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NeighborSpec

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

-- The sibling pair occupies one or two positions after packing.
-- If it splits, only the promoted separator returns to the parent.
inductive Joined where
  | one (p : Page)
  | two (p : Page) (k : Bytes) (q : Page)

namespace Joined

def nodes : Joined → List Child
  | .one p => [(p, stale)]
  | .two p _ q => [(p, stale), (q, stale)]

def keys : Joined → List Bytes
  | .one _ => []
  | .two _ k _ => [k]

def Good (c : Config) : Joined → Prop
  | .one p => p.valid
  | .two p k q => p.valid ∧ Key c k ∧ q.valid

end Joined

def interval {α : Type} (f : Nat → α) (i : Nat) : Nat → List α
  | 0 => []
  | n + 1 => f i :: interval f (i + 1) n

namespace Parent

-- The final separator, when present, is the one that used to
-- follow the higher child. All later pairs keep their old order.
def rebuilt (p : Parent) (x : Joined) : Parts :=
  ⟨interval p.node 0 p.low ++ x.nodes ++ interval p.node (p.high + 1) p.beyond,
   interval p.key 0 p.low ++ x.keys ++ interval p.key p.high p.beyond⟩

def Changed (p : Parent) (x : Joined) :=
  let b := p.rebuilt x
  b.nodes.length ≤ p.n ∧ Finalized p.c b

end Parent

def JoinLaw : Prop :=
  ∀ p : Parent, Supported p.c → p.Adjacent → ∀ x : Joined, x.Good p.c → p.Changed x

end TreeFlow.Repair
