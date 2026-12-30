-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionCreate

namespace TransactionCreate
open MVCC MVCC.PublicMap MVCC.TreeStorage
open TransactionInsert (file results)
open TransactionDirectory (directory page)
open MVCC.TableBytes (encode decode)

def contents : Rows := [(encode file.name, MVCC.TableBytes.empty)]
noncomputable def bytes := decode (directory.image file)

-- Inspect the entire issued extent, including the unused tail. Decode
-- the page through the same reader used for public directory lookups.
theorem layout : directory.image file =
    Spec.image file.format 0 contents ++ List.replicate 39 0 := by
  redb_kernel_refl

theorem read : changed.store number = some bytes := rfl

theorem only {n} (live : Live changed.store n) : n = number := by
  obtain ⟨b, hit⟩ := live
  change (if n = number then some bytes else none) = some b at hit
  split at hit
  · assumption
  · cases hit

theorem pageBytes : Spec.storedPage file.format (TableBytes.store changed.store)
    page (Spec.image file.format 0 contents) := by
  have size : (directory.image file).length = 128 := by
    rw [layout, List.length_append, List.length_replicate]
    rfl
  refine ⟨⟨by decide, by decide, by decide⟩, by decide, List.replicate 39 0, ?_, ?_, ?_⟩
  · rw [← layout]
    exact congrArg some (TableBytes.bytes _)
  · rw [← layout, size]
    rfl
  · rw [← layout, size]
    decide

theorem leaf : Spec.leaf file.format (TableBytes.store changed.store) page contents := by
  refine ⟨(fun h => by cases h), by change 1 < 65536; decide, .cons ?_ .nil,
    ?_, ?_, 0, pageBytes⟩
  · intro _ mem
    cases mem
  · change 12 + 1 < 4294967296
    decide
  · change 13 + 76 < 4294967296
    decide

def closed : Root := some (TableBytes.header page 0 1)
def view : Spec.View := ⟨page, [], contents⟩

theorem held (sum : Nat) (fits : sum < 2 ^ 128) : Holds file.format changed.store
    (some (TableBytes.header page sum 1)) 0 (some view) :=
  ⟨⟨rfl, fits, rfl⟩, ⟨rfl, leaf⟩, by change 1 < 2 ^ 64; decide⟩

theorem stored : Holds file.format changed.store closed 0 (some view) := held 0 (by decide)

theorem lookup {s r} (root : Holds file.format s r 0 (some view)) :
    (api file).resolve s r = some none := by
  have obs := ((DirectoryMap.law file.format file.extra file.name _ _).1 _ _ root).2
  change DirectoryMap.resolve file.format file.name s r =
    (Spec.lookup (encode file.name) contents).bind TableBytes.read at obs
  rw [contents, Spec.lookup, ite_eq_left rfl] at obs
  exact obs.trans results.tableBytes.2.2.2.2.1

theorem resolved : (api file).resolve changed.store closed = some none := lookup stored

theorem decoded {p b} (atP : changed.store p = some b) :
    node file.format b = some (.leaf contents) := by
  cases only ⟨_, atP⟩
  exact (here (p := page) atP).symm.trans (Decode.leaf leaf)

theorem noSiblings {q} : ¬leafTo file.format bytes q := by
  rintro ⟨_, _, _, found, mem, got, _⟩
  cases (decoded read).symm.trans found
  rw [List.eq_of_mem_singleton mem] at got
  have bad := Option.some.inj (results.tableBytes.2.2.2.2.1.symm.trans got)
  cases bad

end TransactionCreate
