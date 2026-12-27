-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryPrimitiveSpec

namespace Direct.Primitive
open Spec TreeFlow PageLog TreeEdit TreeFlow.Grow TreeFlow.RemovePath

-- The two builders share their allocation order across insertion and
-- deletion. The last component is the next free allocation index.
-- The second reservation must be disjoint from the first one too.
noncomputable def buildLeaf (f : Feed) (pick : Separator) (d : Directory)
    (c : Config) (xs : List Entry) (n : Nat) : Action (Cuts.Buffers × Bytes × Nat) :=
  select (Rebuild.divide c xs)
    (let g := f.reserve n (leafSize c (left xs))
     let h := f.reserve (n + 1) (leafSize c (right xs))
     need (g.Fits c d (left xs) ∧
           h.Fits c (PageLog.advance d (g.make (left xs))) (right xs)) <|
     nextWith (boundary pick (left xs) (right xs)) fun k =>
       need (Key c k) (give (.two g h, k, n + 2)))
    (let g := f.reserve n (leafSize c xs)
     need (g.Fits c d xs) (give (.one g, [], n + 1)))

noncomputable def branchGrant (f : Feed) (c : Config) (ks : List Bytes) (n : Nat) :=
  f.reserve n (BranchBuild.size c.keyWidth ks)

noncomputable def buildBranch (f : Feed) (d : Directory) (c : Config)
    (b : Parts) (n : Nat) : Action (Cuts.Buffers × Nat) :=
  select (RemovePath.split c b)
    (let g := branchGrant f c (Lift.leftKeys b) n
     let h := branchGrant f c (Lift.rightKeys b) (n + 1)
     need (Lift.storage c d g (Lift.leftKeys b) ∧
           Lift.storage c (PageLog.advance d (Lift.left b g)) h (Lift.rightKeys b))
       (give (.two g h, n + 2)))
    (let g := branchGrant f c b.keys n
     need (Lift.storage c d g b.keys) (give (.one g, n + 1)))

end Direct.Primitive
