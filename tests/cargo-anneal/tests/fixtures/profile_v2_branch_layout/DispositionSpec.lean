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
open Spec BuilderBudget LeafErase

-- length_of_pairs(0, num_pairs) on a nonempty leaf. For each index,
-- length_of_pairs(i, i + 1) visits those same two columns.
def columnBytes (c : Config) (page : Bytes) :=
  let n := LeafEdit.count page
  (LeafEdit.valueAt c page n - LeafEdit.valueAt c page 0) +
    (LeafEdit.keyAt c page n - LeafEdit.keyAt c page 0)

def removedBytes : List Removal → Nat
  | [] => 0
  | r :: rs => r.value.len + r.key.len + removedBytes rs

inductive Disposition where
  | delete
  | merge
  | rebuild

def disposition (c : Config) (n bytes : Nat) :=
  if n = 0 then Disposition.delete
  else if keyStart c n + bytes < Nat.div c.pageSize 3
    then Disposition.merge else Disposition.rebuild

-- A delete releases the leaf. A merge passes rows to a sibling plan.
-- Only Rebuild permits the in-place fast path, subject to ownership.
-- A single erase runs at guard drop. Bulk erasure runs immediately.
def DeleteLaw : Prop :=
  ∀ c d s p xs page ids one, Supported c → Disjoint d → Present c s d →
    d p = some (.leaf xs) → s p = some page →
    ids ≠ [] → Legal xs.length ids → (one = true → ∃ i, ids = [i]) →
    let n := LeafEdit.count page
    let bytes := columnBytes c page
    let removed := removedBytes (collect c page ids)
    let count := n - ids.length
    let kept := bytes - removed
    let ys := survivors ids 0 xs
    let choice := disposition c count kept
    ids.length ≤ n ∧ removed ≤ bytes ∧ bytes ≤ page.length ∧
    count = ys.length ∧ kept = payload ys ∧
    (choice = .delete ↔ ids.length = xs.length) ∧
    (choice = .merge ↔ ys ≠ [] ∧ leafSize c ys < Nat.div c.pageSize 3) ∧
    Ready c d p .retire ∧
    (choice = .rebuild →
      Ready c d p (.erase xs ids one) ∧
      (∃ db, execute c s [⟨p, .erase xs ids one⟩] = some db ∧
        Enables c s p (.erase xs ids one) ∧ Reads c db p (.leaf ys) ∧
        (EraseTrace.SingleLaw → EraseTrace.BulkLaw →
          Calls c s p (.erase xs ids one))) ∧
      ∀ q old, Fresh d q → Buffer c q old (keyStart c count + kept) →
        Ready c d q (.buildLeaf old ys))

end PageLog
