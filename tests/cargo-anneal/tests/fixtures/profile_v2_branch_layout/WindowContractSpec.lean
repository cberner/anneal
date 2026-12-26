-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WindowRangeSpec

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

-- Check the two streams of arguments to the builder independently of
-- the resulting branch. Read calls cannot contribute any child or key.
inductive Pushed : List Event → List Child → List Bytes → Prop where
  | done : Pushed [] [] []
  | child {es xs ks} (x : Child) : Pushed es xs ks →
      Pushed (pushChild x :: es) (x :: xs) ks
  | key {es xs ks} (id : Nat) (k : Bytes) :
      (id = Site.pushSlice ∨ id = Site.pushBorrowed) → Pushed es xs ks →
      Pushed (pushKey id k :: es) xs (k :: ks)
  | read {es xs ks} (p : Parent) (i : Nat) : Pushed es xs ks →
      Pushed (p.readNode i ++ Repack.asks p i :: es) xs ks

def Filled (es : List Event) (xs : List Arm) :=
  Pushed es (parts xs).nodes (parts xs).keys

def Feed (z : Band) (p : Parent) (rs : List Splice.Child) :=
  let n := z.total p rs
  Filled (oldPush p n 0 0 z.lo ++ (fresh n z.lo rs ++
    oldPush p n z.hi (z.lo + rs.length) (z.remaining p))) (z.arms p rs)

namespace Work

noncomputable def retire (w : Work) := w.p.parent :: w.ids

-- The ancestor repairs run before the old leaves and parent are freed.
-- Compose any such checked repairs that leave those pages untouched.
def Applied (w : Work) (d : Directory) (s : Store) (out : Data) (rs : List Request) :=
  w.Executed out ∧ Verified w.c d s rs ∧
    (∀ p, p ∈ w.retire → Untouched rs p) ∧
    (w.retire.Nodup → ∀ ts, Prepared w.c (final d rs) ts →
      (∀ p, p ∈ w.retire → Untouched ts p) →
      Verified w.c d s (rs ++ (ts ++ w.retire.map SpliceRun.retire)))

-- In production the base page size is 4096. Only fuzzing and test
-- builds expose set_page_size. A parent that will not fit in a u16
-- is too large to take the underfull path at this base page size.
def Counts (w : Work) :=
  let b := parts w.nodes
  (b.keys ≠ [] → Narrow.Result (Narrow.branchChecks w.c b.keys)
    (b.keys.length ≤ 65535 ∧ BranchEnds w.c b.keys)) ∧
  (65536 < w.nodes.length →
    b.keys ≠ [] ∧ Narrow.branchCount.Panics b.keys.length ∧
    (w.c.pageSize ≤ 4096 → Nat.div w.c.pageSize 3 ≤ b.size w.c)) ∧
  (w.c.pageSize ≤ 4096 →
    Narrow.BranchSuccess w.c b.keys →
    w.nodes.length ≤ 65536)

def Outcomes (w : Work) (d : Directory) (s : Store) :=
  let b := parts w.nodes
  (w.nodes = [] → w.Applied d s gone w.requests) ∧
  (w.nodes ≠ [] → w.nodes.length ≤ 65536 →
    Finalized w.c b ∧
    (b.keys = [] → ∃ x, b.nodes = [x] ∧
      Finish.Promote x w.c.pageSize ∧
      w.Applied d s (collapse x.1 x.2.toNat) w.requests) ∧
    (Parts.Under w.c b → Finish.PartialResult b w.c ∧
      w.Applied d s b.result w.requests) ∧
    (b.keys ≠ [] → Nat.div w.c.pageSize 3 ≤ b.size w.c →
      ∀ g : Rebuild.Grant, Lift.storage w.c (final d w.requests) g b.keys →
        Finish.FullResult b w.c g.p ∧
        w.Applied d s (subtree g.p) (w.requests ++ [Lift.single b g])))

end Work

def Law : Prop :=
  ∀ w : Work, ∀ d s, w.Inputs d s →
    Sources w ∧ Bounded w w.initial ∧ Bounded w w.selected ∧
    (Packing.Grants w.c w.grants d 0 w.plan →
      Leaves w d s ∧ Output w d ∧ Feed w.selected w.p w.leaves ∧
        w.Counts ∧ w.Outcomes d s)

end TreeFlow.Window
