-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertTreeSpec
import DeleteTreeSpec
import SeparatorSpec
import SpliceTreeSpec

namespace TreeCheck
open Spec TreeEdit Trusted.MirSemantics

-- Run verifies_pinned_redb_mutator with the pins in SeparatorSpec.lean.
-- It generates the same ByteMir as the standalone separator test for
-- the receipt that includes TreeCheck.verify. Combine those bytes
-- with the constructor, builder and controller captures described in
-- PackingCheckSpec.lean at the same source and toolchain revisions.
--
-- Assume the adapter contracts of AssemblySpec and RouteSpec. The
-- search supplies a path, a slot and a hit or gap in the original
-- rows. The deletion caller identifies the positions to remove.
-- For a cursor flush, SpliceTreeSpec relates the saved leaf and path
-- to the original tree. The caller supplies the ordered nonempty run,
-- retained neighbors and comparison results at the normalized gap.
-- The callbacks supply the separator at the adjacent extrema, the
-- ownership decisions and successful, disjoint allocation grants.
-- These are hypotheses on calls and inputs. No hypothesis specifies
-- the bytes, height, order or topology of the output tree.
--
-- The proofs apply to successful plans. Distinct live leaves bound
-- the input length. In-place deletion keeps the old bytes until the
-- modeled guard drop. Rust lifetime checks, failures and the backing
-- cache are outside the claim. Height counts branch levels.
def Preserve (c : Config) (pick : Spec.Separator) :=
  First c ∧ Miss c ∧ Insert c pick ∧ Delete c pick

-- Preserve is also a hypothesis of single-key deletion contracts.
-- Add the flush conclusion here so those callers need no new premise.
def Production : Prop :=
  PackingCheck.Production ∧
  Separator.Law ByteMir.program ByteMir.tbProgramMeta ∧
  (∀ c cmp, KeyOrder c cmp → ∀ pick, Separates c pick →
    Preserve c pick ∧ Flush.Preserve c pick) ∧
  ∀ c, Preserve (wordKeys c) (fun a _ => a) ∧
    Preserve (byteKeys { c with keyWidth := none }) (byteSeparator none)

noncomputable def specs : SpecsV2 :=
  { property := fun p =>
      p.pointerWidthBits = 64 ∧
      Specifies p 0 "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::new"
        Header.openLeaf ∧ Header.CachedLaw p ∧ Production }

end TreeCheck
