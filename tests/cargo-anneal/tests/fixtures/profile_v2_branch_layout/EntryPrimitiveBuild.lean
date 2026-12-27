-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryPrimitiveBuildSpec
import EntryPrimitive

namespace Direct.Primitive
open Spec TreeFlow PageLog TreeEdit TreeFlow.Grow TreeFlow.RemovePath

theorem leaves (f : Feed) (pick : Separator) (d : Directory)
    (c : Config) (xs : List Entry) (n : Nat) :
    Ensures (buildLeaf f pick d c xs n) (fun z => z.1.Leaf pick c d xs z.2.1) := by
  apply selects
  · intro big
    apply needs
    intro room
    apply thenGives (between pick (left xs) (right xs))
    intro k edge
    apply needs
    intro key
    exact gives ⟨big, room.1, room.2, key, edge⟩
  · intro small
    apply needs
    intro room
    exact gives ⟨small, room⟩

theorem branches (f : Feed) (d : Directory) (c : Config) (b : Parts) (n : Nat) :
    Ensures (buildBranch f d c b n) (fun z => z.1.Branch c d b) := by
  apply selects
  · intro big
    apply needs
    intro room
    exact gives ⟨big, room⟩
  · intro small
    apply needs
    intro room
    exact gives ⟨small, room⟩

end Direct.Primitive
