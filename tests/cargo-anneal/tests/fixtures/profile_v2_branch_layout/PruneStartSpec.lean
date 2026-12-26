-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WindowContractSpec
import RemovePathSpec

namespace TreeFlow.Prune
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget RemovePath
open Window (Work Band)
open Splice (Arm)
open Rebuild (Grant)
open Cascade (Held Protect)

-- The old leaves have distinct numbers. When this parent is the
-- root its leaves account for the whole tree. Neither condition
-- constrains the replacement pages.
structure Source (w : Work) (d : Directory) (s : Store) : Prop where
  inputs : w.Inputs d s
  count : w.count < 2^64
  total : w.above = [] → w.count = w.all.length
  unique : ∀ i j, i < w.p.n → j < w.p.n → w.p.number i = w.p.number j → i = j
  grants : Packing.Grants w.c w.grants d 0 w.plan
  publicSize : w.c.pageSize ≤ 4096
  casts : Narrow.BranchSuccess w.c (Window.parts w.nodes).keys

inductive Start (w : Work) (d : Directory) : Reply → List Request → Prop where
  | empty (none : w.nodes = []) : Start w d .empty w.requests
  | branch (some : w.nodes ≠ []) {r ts}
      (made : Finalize w.c (final d w.requests) (Window.parts w.nodes) r ts) :
    Start w d r (w.requests ++ ts)

-- The original parent and all absorbed pages remain live during
-- ancestor repair. If a reply carries a child or a root, it must
-- remain live after the final batch of releases as well.
def Avoid (ps : List Page) : Reply → Prop
  | .tree p => p ∉ ps
  | .child x => x.1 ∉ ps
  | _ => True

def Safe (w : Work) (e : Directory) (hs : List Driver.Hop) (r : Reply) :=
  Avoid w.retire r ∧
  (r = .empty → hs = [] ∧ w.nodes = []) ∧
  (r ≠ .empty → ∀ d s m p, Sound w.c d s m p e r)

def Initial (w : Work) (d : Directory) (s : Store) (r : Reply)
    (rs : List Request) :=
  w.Executed r.arg ∧ Produced w.c d s rs ∧ Safe w (final d rs) [] r

def StartLaw : Prop :=
  ∀ w d s r rs, Source w d s → Start w d r rs →
    (∀ p, p ∈ w.retire → Held d p) ∧ w.retire.Nodup ∧
    (w.nodes = [] → w.removed = w.all.length) ∧ Initial w d s r rs

end TreeFlow.Prune
