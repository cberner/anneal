-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeStorage

namespace MVCC.DirectoryMap
open TableBytes TreeStorage Spec

-- Read the directory under the version's own header. The count is
-- sufficient fuel because every internal node has at least two
-- children. Check the original number even on an arbitrary store.
noncomputable def entries (c : Config) (s : MVCC.Store) : Root → Option (List Spec.Entry)
  | none => some []
  | some b =>
    let p := atPage b.page
    if number p = b.page then (readTree c (store s) b.count p).map View.rows
    else none

-- A fixed caller supplies the bytes of its table name. A typed hit
-- requires the same stored type, alignment and widths as the reader.
-- An error or a type mismatch grants no handle.
noncomputable def resolve (c : Config) (name : Blob) (s : MVCC.Store) (r : Root) :=
  (entries c s r).bind fun xs => (lookup (encode name) xs).bind read

def rows (v : Option View) := v.elim [] View.rows

def Law :=
  ∀ c extra name s r,
    (∀ h v, Holds c s r h v → entries c s r = some (rows v) ∧
      resolve c name s r = (lookup (encode name) (rows v)).bind read) ∧
    (∀ t, Frame (links c extra) (seed r) s t →
      resolve c name t r = resolve c name s r) ∧
    ∀ p, Reach (children c) s (seed ((resolve c name s r).getD none)) p →
      Reach (links c extra) s (seed r) p

end MVCC.DirectoryMap
