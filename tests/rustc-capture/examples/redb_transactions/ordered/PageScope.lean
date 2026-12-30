-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageEvents

namespace MVCC.PageScope
open TableBytes TreeStorage

-- Expose exactly one tree in a multi-table store. Compare the three
-- fields before packing the physical address so an invalid page cannot
-- look up a valid one with a different order.
def key (p : Spec.Page) := (p.region, p.index, p.order)

def pages (tree : Option Spec.View) := tree.toList.flatMap Spec.View.pages

def cache (s : Store) (tree : Option Spec.View) : Spec.Store :=
  fun p => if key p ∈ (pages tree).map key then store s p else none

-- The role-preserving branch decoder is shared by directory and
-- table calls. Edges to another schema are handled at the directory.
def Law :=
  ∀ c s r h tree, Holds c s r h tree →
    PageEvents.Consistent s (cache s tree) ∧
    Update.Valid c (cache s tree) h tree ∧
    PublicMap.Same s (cache s tree) tree ∧
    (∀ p, (cache s tree p ≠ none ↔ p ∈ pages tree)) ∧
    ∀ n, Reach (children c) s (seed r) n ↔
      ∃ p, p ∈ pages tree ∧ number p = n

end MVCC.PageScope
