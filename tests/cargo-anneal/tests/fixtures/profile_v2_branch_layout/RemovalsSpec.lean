-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafHeaderSpec
import EraseTraceSpec
import BulkScanSpec
import BulkMovesSpec

namespace Removals
open Trusted.MirAst Trusted.MirSemantics Spec PageInput LeafErase

-- remove_indices collects the two columns independently. Reconstruct the
-- plan from their projections and the adjacent-index and last-index checks.
def Collected : Prop :=
  ∀ c s p xs page (indices : List Nat) (ds : List Removal),
    leaf c s p xs → s p = some page →
    (∀ i a b, indices[i]? = some a → indices[i + 1]? = some b → a < b) →
    (∀ a, indices.getLast? = some a → a < xs.length) →
    ds.map Removal.index = indices →
    ds.map Removal.key =
      indices.map (field (keyStart c xs.length) (xs.map Prod.fst)) →
    ds.map Removal.value =
      indices.map (field (valueStart c xs) (xs.map Prod.snd)) →
    Safe false c xs.length (leafSize c xs) ds page ∧
    Erased c p xs indices page
      (removeRanges false c xs.length (leafSize c xs) ds page)

noncomputable def specs : SpecsV2 :=
  { property := fun p =>
      p.pointerWidthBits = 64 ∧
      Specifies p 0 "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::new"
        Header.openLeaf ∧ Header.CachedLaw p ∧
      Compact.Law .hole ∧ Compact.Law .tail ∧
      EraseTrace.SingleLaw ∧ EraseTrace.BulkLaw ∧ Collected ∧
      EraseRoute.Accessors ∧ EraseRoute.Single.Law ∧ EraseRoute.Single.Executed ∧
      EraseRoute.Bulk.OnSelection EraseRoute.Bulk.Args.Collected ∧
      EraseRoute.Bulk.OnSelection EraseRoute.Bulk.Args.Patched ∧
      EraseRoute.Bulk.OnSelection EraseRoute.Bulk.Args.Executed ∧
      EraseRoute.Bulk.OnSelection EraseRoute.Bulk.Args.Removing }

end Removals
