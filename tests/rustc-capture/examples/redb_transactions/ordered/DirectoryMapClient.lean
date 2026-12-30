-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DirectoryMap
import TreeStorageClient

namespace MVCC.DirectoryMap.Client
open TableBytes TreeStorage Spec

-- Supplying an actual directory view with a typed empty descriptor
-- succeeds. Dropping the name from the directory changes the result.
theorem distinguish (law : Law) {c : Config} {name : Blob} {s : MVCC.Store}
    {r : Root} {h : Nat} {v : View} (valid : Holds c s r h (some v))
    (row : v.rows = [(encode name, empty)]) :
    resolve c name s r = some none ∧ resolve c name s none = none := by
  have hit := ((law c (children c) name s r).1 h _ valid).2
  change resolve c name s r = (lookup (encode name) v.rows).bind read at hit
  rw [row, lookup, ite_eq_left rfl] at hit
  exact ⟨hit, rfl⟩

theorem noRoot (c : Config) (name : Blob) (s : MVCC.Store) :
    resolve c name s none = none := rfl

end MVCC.DirectoryMap.Client
