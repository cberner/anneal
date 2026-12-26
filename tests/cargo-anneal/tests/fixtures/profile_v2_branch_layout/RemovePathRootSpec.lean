-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemovePathPlanSpec

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

-- The length of a one-leaf tree comes from that leaf. For a branch
-- root the structural model bounds each searched leaf by the tree
-- length. It need not specify the bytes of any resulting page.
def Count (d : Directory) (p : Page) (n : Nat) :=
  n < 2 ^ 64 ∧ ∀ xs, d p = some (.leaf xs) → xs.length = n

inductive Install (c : Config) (e : Directory) :
    Reply → Option Child → List Request → Prop where
  | empty : Install c e .empty none []
  | tree (q : Page) : Install c e (.tree q) (some (q, stale)) []
  | child (x : Child) : Install c e (.child x) (some x) []
  | leaf (j : Job) (buf : Bytes) (space : Storage j.a.c e j.a.q buf
      (keyStart j.a.c j.a.kept + j.a.bytes)) :
    Install c e (.leaf j) (some (j.a.q, stale))
      [⟨j.a.q, .buildLeaf buf (j.a.survivorsOf j.xs)⟩]
  | branch (b : Parts) (g : Grant) (space : Storage c e g.p g.buf (b.size c)) :
    Install c e (.branch b) (some (g.p, stale)) [Lift.single b g]

def endRoot (n : Nat) : Option Child → Data
  | none => absent
  | some x => present (header x.1 x.2.toNat n)

def AtRoot (d : Directory) (n : Nat) : Option Child → Prop
  | none => n = 0
  | some x => Held d x.1

def Placed (c : Config) (d : Directory) (s : Store) (n : Nat) (r : Reply)
    (root : Option Child) (ts : List Request) :=
  Produced c d s ts ∧ AtRoot (final d ts) n root ∧
    ∃ es, Finish.Write c r.arg n es (endRoot n root)

def RootLaw : Prop :=
  ∀ c d s p m n e db r root ts, Inputs c d s → Count d p n → Inputs c e db →
    Sound c d s m p e r → Install c e r root ts →
    Placed c e db (n - m) r root ts

end TreeFlow.RemovePath
