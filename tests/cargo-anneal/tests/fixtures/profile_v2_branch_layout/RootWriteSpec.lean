-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlowVectorSpec
import SingleFlowSpec
import NarrowPlanSpec
import CutEffectSpec

namespace TreeFlow.Finish
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

def last (root : Data) := stores body_6 58 60 (success unit) root
def PathTo (root : Data) := Path body_6 (fun _ => False) (last root)

def initial (c : Config) (old arg : Data) (length : Nat) :=
  pack [(1, helper c), (2, arg), (3, .word length), (1000, old)]

def Write (c : Config) (arg : Data) (length : Nat) (events : List Event)
    (root : Data) :=
  ∀ old, PathTo root 0 (initial c old arg length) events

def Empty (c : Config) := Write c gone 0 [] absent

def Keep (c : Config) (p : Page) (n : Nat) :=
  Write c (subtree p) n [setRoot p 999 n] (present (header p 999 n))

def Collapse (c : Config) (x : Child) (n : Nat) :=
  Write c (collapse x.1 x.2.toNat) n [setRoot x.1 x.2.toNat n]
    (present (header x.1 x.2.toNat n))

def FinishBranch (b : Parts) (c : Config) (q : Page) (n : Nat) :=
  Write c b.result n (b.construct c q ++ [setRoot q 999 n])
    (present (header q 999 n))

def selector (single : Bool) (ids : List Nat) :=
  match single, ids with
  | true, [i] => one i
  | _, _ => many ids

def push (a : Cut) (sel : Data) :=
  Event.call Site.exceptDeleted [leafBuilder, a.rd, sel] unit

def FinishLeaf (a : Cut) (sel : Data) :=
  let c := a.c
  let kw := Event.call Site.keyWidth [] (width c.keyWidth)
  let vw := Event.call Site.valueWidth [] (width c.valueWidth)
  let count := Event.call Site.pairCount [a.rd] (.word a.n)
  let del := Event.call Site.removedCount [sel] (.word a.ids.length)
  let n := a.kept
  Write c (pendingLeaf a.page sel) n
    [kw, vw, .call Site.newLeafView [.bytes a.page, width c.keyWidth, width c.valueWidth] a.rd,
     count, del, kw, vw, newLeaf c n, push a sel,
     .call Site.buildLeaf [leafBuilder] (success (writable a.q)),
     count, del, .call Site.builtNumber [writable a.q] (num a.q), setRoot a.q 999 n]
    (present (header a.q 999 n))

def Selected (a : Cut) (single : Bool) :=
  let sel := selector single a.ids
  let insert := match single, a.ids with
    | true, [i] => Event.call Site.exceptOne [leafBuilder, a.rd, present (.word i)] unit
    | _, _ => Event.call Site.exceptIndexes [leafBuilder, a.rd, a.ix] unit
  Trace body_26 [sel] [] (.word a.ids.length) ∧
  Trace body_80 [leafBuilder, a.rd, sel] [insert] unit ∧
    FinishLeaf a sel

def Promote (x : Child) (pageSize : Nat) :=
  Trace body_76 [branchBuilder, .word pageSize]
    [.call Site.singleChild [branchBuilder] (present (entryChild x))]
    (success (collapse x.1 x.2.toNat))

noncomputable def prepare (b : Parts) (c : Config) : List Event :=
  [.call Site.singleChild [branchBuilder] absent, .call Site.branchSize [branchBuilder] (.word (b.size c))]

def held (b : Parts) :=
  Event.call Site.takeParts [branchBuilder] (.fields [b.childrenArg, b.keysArg])

def PartialResult (b : Parts) (c : Config) :=
  Trace body_76 [branchBuilder, .word c.pageSize]
    (prepare b c ++ [held b]) (success b.result)

def FullResult (b : Parts) (c : Config) (q : Page) :=
  Trace body_76 [branchBuilder, .word c.pageSize]
    (prepare b c ++ Branch.build q) (success (subtree q))

end TreeFlow.Finish

namespace TreeFlow.Finish
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

-- The store may already have retired the old leaf. Finish with the
-- saved image and the original indices, even if the number is reused.
def LeafLaw : Prop :=
  ∀ a : Cut, ∀ d s xs, Supported a.c → Disjoint d → Present a.c s d →
    d a.p = some (.leaf xs) → s a.p = some a.page → a.ids ≠ [] →
    Legal xs.length a.ids → a.choice = .merge →
    let ys := a.survivorsOf xs
    a.kept = ys.length ∧
    (∀ single, (single = true → ∃ i, a.ids = [i]) → Selected a single) ∧
    ∀ d' s' old, Disjoint d' → Present a.c s' d' →
      Storage a.c d' a.q old (keyStart a.c a.kept + a.bytes) →
      Verified a.c d' s' [⟨a.q, .buildLeaf old ys⟩]

-- Singletons and ordinary pages discharge this condition internally.
-- For a multi-key oversized branch, successful narrowing of each
-- variable offset is a separate check from granting a large buffer.
def Extra (c : Config) (b : Parts) :=
  Narrow.BranchSuccess c b.keys

def BranchLaw : Prop :=
  ∀ c b, Supported c → Parts.Fits c b → b.keys ≠ [] →
    b.size c < 2 ^ 63 ∧
    (Parts.Under c b → PartialResult b c ∧ ∀ q n, FinishBranch b c q n) ∧
    (Nat.div c.pageSize 3 ≤ b.size c → ∀ q, FullResult b c q) ∧
    ∀ d s q old, Disjoint d → Present c s d →
      Storage c d q old (b.size c) → Extra c b →
      Verified c d s [⟨q, b.build old⟩]

def Law : Prop :=
  (∀ c, Empty c) ∧ (∀ c p n, Keep c p n) ∧
  (∀ (c : Config) x n, Promote x c.pageSize ∧ Collapse c x n) ∧
  (∀ p sum n, Trace body_50 [num p, .word sum, .word n] [] (header p sum n)) ∧
  LeafLaw ∧ BranchLaw

end TreeFlow.Finish
