-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafHeaderSpec
import EditTraceSpec
import SpaceRouteSpec
import InsertRouteSpec
import EditViewsSpec

namespace Edits
open Trusted.MirAst Trusted.MirSemantics Spec PageInput

-- Reopen every output, including a shortened leaf with unused trailing
-- bytes, and check the range and slice returned for every surviving row.
def Reopen : Prop :=
  ∀ c p page out xs ys i v, LeafEdit.Edited c p page out xs ys i v →
    page.length < 2 ^ 63 → fits c.keyWidth → fits c.valueWidth →
    ∃ bs, Reader.Leaf c out ys bs

-- The receipt selects the constructor. Dispatch checks the value flow
-- of the two guards, the page wrapper and each edit up to its last
-- offset update. EditExec checks the corresponding Tree Borrows calls
-- and the remaining writes against the byte operations in LeafEdit.
noncomputable def specs : SpecsV2 :=
  { property := fun p =>
      p.pointerWidthBits = 64 ∧
      Specifies p 0 "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::new"
        Header.openLeaf ∧ Header.CachedLaw p ∧
      LeafEdit.SpaceLaw ∧ Space.InsertLaw ∧ Space.ReplaceLaw ∧
      LeafEdit.PatchLaw ∧ LeafEdit.ReplaceLaw ∧
      LeafEdit.InsertLaw ∧ EditExec.UpdateLaw true ∧ EditExec.UpdateLaw false ∧
      EditExec.ReplaceLaw ∧ EditExec.InsertLaw ∧ Reopen ∧
      EditViews.Law ∧ SpaceRoute.InsertLaw ∧ SpaceRoute.ReplaceLaw ∧
      EditRoute.ReplaceLaw ∧ EditRoute.PatchLaw ∧ InsertRoute.InsertLaw }

end Edits
