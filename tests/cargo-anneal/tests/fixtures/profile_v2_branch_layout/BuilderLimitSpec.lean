-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BuilderBudgetSpec

namespace BuilderBudget
open Spec

-- check_entry_lengths limits both individual fields to 3 GiB
-- and any pair to 3.75 GiB on the pinned 64-bit target.
def pairLimit := 4026531840
def fieldLimit := 3221225472

-- A hit may keep a different encoding of the same key. Reserve
-- room for the four-byte header and both four-byte ends even if
-- the retained key and new value exceed the public input budget.
def storedLimit := 4294967283

def Pairs (xs : List Entry) :=
  ∀ x, x ∈ xs → x.1.length + x.2.length ≤ storedLimit

def Keys (ks : List Bytes) :=
  ∀ k, k ∈ ks → k.length ≤ fieldLimit

-- These bounds cover computing the request even before splitting two
-- full siblings. They also bound running totals of the input payloads.
def Requests : Prop :=
  (∀ (c : Config) xs, Pairs xs → xs.length ≤ 131070 →
    leafSize c xs < 2 ^ 63) ∧
  (∀ (c : Config) ks, Keys ks → ks.length ≤ 131071 →
    BranchBuild.size c.keyWidth ks < 2 ^ 63)

-- A single oversized entry needs a larger allocation. Its absolute
-- end still fits a u32. Fixed columns have no u32 end on the page.
def Limits : Prop :=
  (∀ (c : Config) xs, c.pageSize < 4294967296 → Pairs xs →
    (xs.length = 1 ∨ leafSize c xs ≤ c.pageSize) → LeafEnds c xs) ∧
  (∀ (c : Config) ks, c.pageSize < 4294967296 → Keys ks →
    (ks.length = 1 ∨ BranchBuild.size c.keyWidth ks ≤ c.pageSize) →
    BranchEnds c ks)

end BuilderBudget
