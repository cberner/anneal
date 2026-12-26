-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageCallsSpec

namespace PageLog
open Spec

def Tracked (d : Directory) (t : View) :=
  ∀ p, p ∈ t.pages → ∃ node, d p = some node

-- Structural choices are inputs from the tree algorithm. They say
-- which children, rows and separators the caller chose. They do not
-- mention the bytes of the resulting store. A promoted branch can be
-- new, redirected or unchanged. A single child needs no promotion.
inductive Shape (c : Config) (s : Store) (d : Directory) (rs : List Request) :
    Nat → List Entry → List View → Prop where
  | keep {h v} (old : WellFormedTree c s h v) (live : Tracked d v)
      (keep : ∀ p, p ∈ v.pages → Untouched rs p) :
      Shape c s d rs h v.rows [v]
  | leaves {xs vs} (plan : Plan c xs (vs.map View.rows))
      (atPage : ∀ v, v ∈ vs → v.below = [] ∧
        final d rs v.root = some (.leaf v.rows)) :
      Shape c s d rs 0 xs vs
  | join {h xs ys l r}
      (left : Shape c s d rs h xs l) (right : Shape c s d rs h ys r) :
      Shape c s d rs h (xs ++ ys) (l ++ r)
  | promote {h xs vs p ks}
      (children : Shape c s d rs h xs vs) (bounds : Endpoints c vs ks)
      (atPage : final d rs p = some (.branch (vs.map View.root) ks))
      (unique : (assemble p vs).pages.Pairwise (fun a b => a ≠ b)) :
      Shape c s d rs (h + 1) xs [assemble p vs]

-- Recover the byte premises of the original tree proof. This also
-- covers an empty forest when deletion removes the final leaf.
def RootLaw : Prop :=
  ∀ c d s rs, Supported c → Disjoint d → Present c s d → Prepared c d rs →
    ∃ db, execute c s rs = some db ∧
      ∀ h xs vs, Shape c s d rs h xs vs →
        Rebuild c s db h xs vs ∧
        (Transitive c → ordered c xs →
          contents vs = xs ∧ subtrees c db h vs ∧
          ∀ v, v ∈ vs →
            readTree c db (h + 1) v.root = some v ∧
            ∀ p, p ∈ v.pages → ∃ node, Reads c db p node)

end PageLog
