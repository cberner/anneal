-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FillRepairSpec
import RouteSpec

namespace PackingCheck
open FillBounds
open Spec Trusted.MirSemantics

-- To replay, set ANNEAL_TEST_REDB to a clean checkout of cberner/redb
-- at c64caaa41b960e0daa5bb3e06e91f88387c39dda. With nightly-2026-05-31
-- on x86_64-unknown-linux-gnu and Lean 4.35.0, run
--
-- cargo --config ci/test-profile.toml test --locked --offline \
--   -p cargo-anneal-tests --no-default-features --test profile_v2_e2e \
--   -- --ignored verifies_pinned_redb_leaf_occupancy
--
-- The first receipt covers the four leaf predicates. The second uses
-- the unmodified leaf constructor as the primary selection. Its spec
-- includes the supplementary MIR from AssemblySpec and RouteSpec.
-- The relevant btree_base.rs and btree_mutator.rs are unchanged from
-- 9203dbccaaf0021baab2898820f32888c4120197. The test compares five
-- decision blocks in the adapters with the c64caaa sources.
-- The iterator expansions and projections of calls, storage, drops
-- and borrows still rely on the contracts in those two modules.
-- These proofs check the builders and plans on successful requests.
-- They do not cover the backing cache, allocator or guard lifetimes.
--
-- The reader obtains its count from the first four bytes. The builder
-- and controller traces consume that same count. The page log proves
-- byte validity under the disjoint buffer and successful conversion
-- conditions in the individual write contracts.
def Production : Prop :=
  Dispatch.Builders ∧ Dispatch.Gate.Code ∧ RouteCode.Law ∧
  TreeFlow.Fill.Law ∧ PageLog.Law ∧ PlanDelete.ToPlan ∧
  Runs ∧ BuildLeaves ∧ BuildBranches ∧ LeafBatches ∧ BranchBatches ∧
  Erase ∧ Siblings ∧ Windows ∧ BranchSiblings ∧ Roots

noncomputable def specs : SpecsV2 :=
  { property := fun p =>
      p.pointerWidthBits = 64 ∧
      Specifies p 0 "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::new"
        Header.openLeaf ∧ Header.CachedLaw p ∧ Production }

end PackingCheck
