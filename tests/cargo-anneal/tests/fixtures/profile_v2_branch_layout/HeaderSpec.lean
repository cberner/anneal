-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafHeaderSpec
import BranchReaderSpec

namespace Header
open Trusted.MirAst Trusted.MirSemantics Spec PageInput

noncomputable def specs : SpecsV2 :=
  { property := fun p =>
      p.pointerWidthBits = 64 ∧
      Specifies p 0 "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::new"
        openLeaf ∧ CountLaw p ∧ InputLaw p ∧
      Fields.LeafFieldLaw ∧ Fields.BranchFieldLaw ∧
      Count.Accessor ∧ CachedLaw p ∧ BranchReader.Law }

end Header
