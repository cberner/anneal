-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BatchSpec
import BuilderPlanSpec

namespace TreeFlow.Rebuild
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget LeafCall

structure Fit (c : Config) (xs : List Entry) : Prop where
  count : xs.length ≤ 131070
  nonempty : xs ≠ []
  pairs : Pairs xs
  ordered : Spec.ordered c xs
  keys : Width c.keyWidth (xs.map Prod.fst)
  values : Width c.valueWidth (xs.map Prod.snd)

structure Grant where
  p : Page
  buf : Bytes

namespace Grant

def Fits (g : Grant) (c : Config) (d : Directory) (xs : List Entry) :=
  Storage c d g.p g.buf (leafSize c xs) ∧
    Narrow.LeafSuccess c xs

def make (g : Grant) (xs : List Entry) : Request := ⟨g.p, .buildLeaf g.buf xs⟩

noncomputable def image (g : Grant) (c : Config) (xs : List Entry) :=
  ((layout c xs).build g.buf xs).page

end Grant

noncomputable def cut (xs : List Entry) :=
  clamp xs.length (division (Nat.div (Spec.payload xs) 2) xs)

def onePage (c : Config) (d : Directory) (s : Store) (xs : List Entry)
    (g : Grant) :=
  Verified c d s [g.make xs] ∧
    Fields.LeafFields c (g.image c xs) xs

def twoPages (c : Config) (d : Directory) (s : Store) (xs : List Entry)
    (g h : Grant) :=
  let j := cut xs
  let l := xs.take j
  let r := xs.drop j
  Verified c d s [g.make l, h.make r] ∧
    Fields.LeafFields c (g.image c l) l ∧
    Fields.LeafFields c (h.image c r) r

-- Both grants still exclude the source. An owned or deferred value
-- guard can outlive this call. Live pages only see retirement afterwards.
def releasedAfter (c : Config) (d : Directory) (s : Store)
    (rs : List Request) (p : Page) :=
  Verified c d s (rs ++ [⟨p, .retire⟩])

def Packed (c : Config) (d : Directory) (s : Store) (xs : List Entry) :=
  leafSize c xs < 2 ^ 63 ∧
    (¬divide c xs → ∀ g : Grant, g.Fits c d xs →
      onePage c d s xs g ∧
      ∀ p node, d p = some node → releasedAfter c d s [g.make xs] p) ∧
    (divide c xs →
      let j := cut xs
      let l := xs.take j
      let r := xs.drop j
      0 < j ∧ j < xs.length ∧ l.length = j ∧
      ∀ g h : Grant, g.Fits c d l → h.Fits c (PageLog.advance d (g.make l)) r →
        twoPages c d s xs g h ∧
        ∀ p node, d p = some node →
          releasedAfter c d s [g.make l, h.make r] p)

def PackLaw : Prop :=
  ∀ c d s xs, Supported c → Disjoint d → Present c s d → Fit c xs → Packed c d s xs

end TreeFlow.Rebuild
