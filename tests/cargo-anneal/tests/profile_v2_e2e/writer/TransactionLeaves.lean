-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionFill

namespace TransactionFill
open MVCC MVCC.TreeStorage MVCC.PublicMap
open TransactionInsert (file results row)
open TransactionCreate (number)
open TransactionDirectory (key page)
open TransactionReplace (result value)
open TransactionChange (rows)

-- Both allocations now contain one variable-key, variable-value
-- entry. Decode the bytes actually written, including tail padding.
theorem singleton {s : Store} {p : Spec.Page} {k v bytes : Spec.Bytes}
    (sum pad : Nat) (live : s (TableBytes.number p) = some (TableBytes.decode bytes))
    (image : bytes = Spec.image file.format 0 [(k, v)] ++ List.replicate pad 0)
    (size : bytes.length = 64 * 2 ^ p.order) (small : 64 * 2 ^ p.order < 2 ^ 64)
    (valid : p.valid) (checksum : sum < 2 ^ 128)
    (fitsKey : 12 + k.length < 4294967296) (fitsValue : 12 + k.length + v.length < 4294967296) :
    Holds file.format s (some (TableBytes.header p sum 1)) 0 (some ⟨p, [], [(k, v)]⟩) := by
  have full : Spec.storedPage file.format (TableBytes.store s) p
      (Spec.image file.format 0 [(k, v)]) := by
    refine ⟨valid, by decide, List.replicate pad 0, ?_, ?_, ?_⟩
    · rw [← image, TableBytes.store, live, Option.map_some, TableBytes.bytes]
    · rw [← image, size]
      rfl
    · rw [← image, size]
      exact small
  have leaf : Spec.leaf file.format (TableBytes.store s) p [(k, v)] := by
    refine ⟨(fun h => by cases h), by change 1 < 65536; decide, .cons ?_ .nil,
      ?_, ?_, 0, full⟩
    · intro _ mem
      cases mem
    · change 12 + [k].flatten.length < 4294967296
      simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using fitsKey
    · change 12 + [k].flatten.length + [v].flatten.length < 4294967296
      simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using fitsValue
  exact ⟨⟨rfl, checksum, rfl⟩, ⟨rfl, leaf⟩, by change 1 < 2 ^ 64; decide⟩

def selected : Spec.View := ⟨WriterPage.page, [], rows⟩
def directory : Spec.View := ⟨page, [], [(key, value)]⟩

theorem dataPage {s : Store} (sum : Nat) (checksum : sum < 2 ^ 128)
    (live : s 1 = some (TableBytes.decode (row.image file))) :
    Holds file.format s (some ⟨1, sum, 1⟩) 0 (some selected) :=
  singleton (p := WriterPage.page) (k := FirstInsert.key false) (v := FirstInsert.value false)
    sum 43 live (by redb_kernel_refl) (by redb_kernel_refl) (by decide)
    ⟨by decide, by decide, by decide⟩ checksum (by decide) (by decide)

theorem replacedPage {s : Store} (live : s number = some (TableBytes.decode result)) :
    Holds file.format s TransactionCreate.closed 0 (some directory) :=
  singleton (p := page) (k := key) (v := value) 0 39 live
    (by redb_kernel_refl) (by redb_kernel_refl) (by decide)
    ⟨by decide, by decide, by decide⟩ (by decide) (by decide) (by decide)

end TransactionFill
