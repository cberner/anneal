-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionPayment

namespace TransactionReplace
open MVCC Update TreeFlow
open TransactionInsert (file results)
open TransactionDirectory (page image)
open TransactionCreate (view contents)

-- Allow unrelated pages, including the new row, beside the directory.
-- Only this order-one page is in scope for the directory worker.
def Loaded (s : Store) := s (TableBytes.number page) = some (TableBytes.decode image)

theorem scope {s : Store} (atPage : Loaded s) :
    cache = PageScope.cache s (some view) := by
  funext p
  have mem : PageScope.key p ∈ (PageScope.pages (some view)).map PageScope.key ↔
      p.region = page.region ∧ p.index = page.index ∧ p.order = page.order := by
    change PageScope.key p ∈ [PageScope.key page] ↔ _
    simp only [List.mem_singleton, PageScope.key, Prod.mk.injEq]
  unfold PageScope.cache cache PageLog.put
  split
  · rename_i eq
    rw [ite_eq_left (mem.mpr eq)]
    cases p
    obtain ⟨rfl, rfl, rfl⟩ := eq
    unfold Loaded at atPage
    rw [TableBytes.store, atPage, Option.map_some, TableBytes.bytes]
  · rename_i ne
    rw [ite_eq_right (fun h => ne (mem.mp h))]

theorem consistent {s : Store} (atPage : Loaded s) :
    PageEvents.Consistent s cache := by
  intro p bs hit
  unfold cache PageLog.put at hit
  split at hit
  · rename_i eq
    cases p
    obtain ⟨rfl, rfl, rfl⟩ := eq
    cases hit
    refine ⟨⟨by decide, by decide, by decide⟩, ?_⟩
    unfold Loaded at atPage
    rw [TableBytes.store, atPage, Option.map_some, TableBytes.bytes]
  · cases hit

theorem valid : Spec.leaf file.format cache page contents := by
  obtain ⟨yes, count, keys, keyWidth, valueWidth, pad, shape, positive, tail,
    read, fit, size⟩ := TransactionCreate.leaf
  refine ⟨yes, count, keys, keyWidth, valueWidth, pad, shape, positive, tail, ?_, fit, size⟩
  have atPage : TableBytes.store TransactionCreate.changed.store page = some image :=
    congrArg some (TableBytes.bytes _)
  exact atPage.symm.trans read

theorem only {p v} (hit : dir p = some v) : p = page ∧ v = .leaf contents := by
  unfold dir PageLog.put at hit
  split at hit
  · rename_i eq
    cases p
    obtain ⟨rfl, rfl, rfl⟩ := eq
    exact ⟨rfl, (Option.some.inj hit).symm⟩
  · cases hit

theorem table : Table.Ready update.db file.format source := by
  refine ⟨?_, ⟨Direct.Example.Pages.supported false, ?_, ?_⟩, ⟨rfl, valid⟩,
    by change 1 < 2 ^ 64; decide, ?_⟩
  · intro p
    change Direct.mark (cache p) = Direct.mark (dir p)
    unfold cache dir PageLog.put
    split <;> rfl
  · intro p q _ _ a b ne
    exact False.elim (ne ((only a).1.trans (only b).1.symm))
  · intro p v hit
    obtain ⟨rfl, rfl⟩ := only hit
    exact valid
  · intro t eq
    cases eq
    constructor
    · intro p mem
      cases List.eq_of_mem_singleton mem
      exact ⟨.leaf contents, rfl⟩
    · intro p mem
      cases List.eq_of_mem_singleton mem
      constructor
      · intro xs atLeaf
        cases Option.some.inj atLeaf
        exact bytes
      · intro ps ks branch
        cases branch

end TransactionReplace
