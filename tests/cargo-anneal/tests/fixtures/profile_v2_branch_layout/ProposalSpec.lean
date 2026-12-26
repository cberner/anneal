-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeEffectSpec
import NarrowPlanSpec

namespace TreeFlow.Proposal
open Spec PageLog BuilderBudget

-- A proposed build names the rows or children and a storage grant.
-- Require only machine-sized input counts. Neither the u16 count,
-- the u32 ends nor a successful conversion is a premise.
def Input (c : Config) (d : Directory) (p : Page) : Op → Prop
  | .buildLeaf old xs =>
    Fresh d p ∧ Buffer c p old (leafSize c xs) ∧
      xs ≠ [] ∧ xs.length < 2^64 ∧ ordered c xs ∧
      Width c.keyWidth (xs.map Prod.fst) ∧
      Width c.valueWidth (xs.map Prod.snd)
  | .buildBranch old ps ks _ =>
    Fresh d p ∧ Buffer c p old (BranchBuild.size c.keyWidth ks) ∧
      ks ≠ [] ∧ ks.length < 2^64 ∧ ps.length = ks.length + 1 ∧
      childrenValid ps ∧ Width c.keyWidth ks
  | op => Ready c d p op

def Offered (c : Config) (d : Directory) : List Request → Prop
  | [] => True
  | r :: rest => Input c d r.target r.op ∧ Offered c (advance d r) rest

noncomputable def conversions (c : Config) : Op → List Narrow.Check
  | .buildLeaf _ xs => Narrow.leafChecks c xs
  | .buildBranch _ _ ks _ => Narrow.branchChecks c ks
  | _ => []

def Exact (c : Config) (rs : List Request) :=
  ∀ r, r ∈ rs → Narrow.Clean (conversions c r.op)

def Fails (ts : List Narrow.Check) :=
  ∃ before x after, ts = before ++ x :: after ∧
    Narrow.Clean before ∧ x.1.Panics x.2 ∧ ¬x.1.Returns x.2

-- This is a classification of the requested conversions. If a
-- conversion fails, the guarantee covers the complete preceding
-- writes and the exact earlier casts in the same build. The failed
-- call need not restore its buffer.
def Outcome (c : Config) (d : Directory) (s : Store) (rs : List Request) :=
  (Exact c rs ∧ Verified c d s rs) ∨
    ∃ before r after, rs = before ++ r :: after ∧
      Exact c before ∧ Verified c d s before ∧
      ¬Ready c (final d before) r.target r.op ∧ Fails (conversions c r.op)

def Law : Prop :=
  ∀ c d s rs, Supported c → Disjoint d → Present c s d →
    Offered c d rs → Outcome c d s rs

end TreeFlow.Proposal
