-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlowBranchSpec
import BuilderLimitSpec

namespace TreeFlow
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

abbrev Child := Page × BitVec 128

def entryChild (x : Child) := Data.fields [num x.1, .word x.2.toNat]
def pushChild (x : Child) :=
  Event.call Site.pushChild [branchBuilder, num x.1, .word x.2.toNat] unit

def pushKey (id : Nat) (key : Bytes) :=
  Event.call id [branchBuilder, .bytes key] unit

def nodeSum (nodes : List Child) (i : Nat) :=
  match nodes[i]? with
  | some x => x.2
  | none => stale

structure Parts where
  nodes : List Child
  keys : List Bytes

namespace Parts

def pages (b : Parts) := b.nodes.map Prod.fst
def children (b : Parts) := b.nodes.map entryChild
def separators (b : Parts) := b.keys.map Data.bytes
def childrenArg (b : Parts) := Data.vector b.children
def keysArg (b : Parts) := Data.vector b.separators
def result (b : Parts) := pendingBranch b.children b.separators

def build (b : Parts) (buf : Bytes) :=
  Op.buildBranch buf b.pages b.keys (nodeSum b.nodes)

noncomputable def size (b : Parts) (c : Config) :=
  BranchBuild.size c.keyWidth b.keys

structure Fits (c : Config) (b : Parts) : Prop where
  count : b.nodes.length = b.keys.length + 1
  limit : b.keys.length ≤ 65535
  valid : childrenValid b.pages
  width : Width c.keyWidth b.keys
  lengths : Keys b.keys

-- A root built from an underfull branch needs no additional offset
-- bound. Its byte count is strictly smaller than one ordinary page.
def Under (c : Config) (b : Parts) :=
  b.keys ≠ [] ∧ b.size c < Nat.div c.pageSize 3

def construct (b : Parts) (c : Config) (q : Page) : List Event :=
  [.call Site.keyWidth [] (width c.keyWidth), Branch.create c b.nodes.length] ++
    b.nodes.map pushChild ++ b.keys.map (pushKey Site.pushBorrowed) ++ Branch.build q

end Parts

def header (p : Page) (sum n : Nat) := Data.fields [num p, .word sum, .word n]
def setRoot (p : Page) (sum n : Nat) :=
  Event.call Site.newRoot [num p, .word sum, .word n] (header p sum n)

-- The root field contains a reference to a cell outside all caller
-- locals. Check its new contents after the store and the return step.
def stores (b : Trusted.MirAst.Body) (last exit : Nat) (out root : Data)
    (pc : Nat) (s : Regs) :=
  pc = last ∧ ∃ t u, Dispatch.step b last s = some (t, .jump exit) ∧
    Dispatch.step b exit t = some (u, .done out) ∧ u 1000 = some root

end TreeFlow
