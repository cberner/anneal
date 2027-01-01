-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiTreeSpec

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi

-- The successful branch of each operation. Limits are the checked
-- arithmetic and allocation preconditions, including the new pair.
def Inserts := ∀ n f (k v : Key f) raw pos,
  duplicate n k v raw pos ∧ treeInsert n n 1 k v raw (present unit) ∧
  (n + 1 < 2 ^ 64 →
    treeInsert n (n+1) 0 k v raw absent ∧
    ∀ req cap, singleton n k v req cap ∧
      ∀ m len, m + 1 < 2 ^ 64 → len + (bytes f v).length < 2 ^ 64 →
        promotion n k v raw pos m len req cap)

def Removes := ∀ n f (k v : Key f) raw, miss n k v raw ∧ last n k v raw ∧
  ∀ tail sum m len cap, reduction n k v raw tail sum m len cap

def Removals := ∀ n k, unloaded n k ∧ ∀ f g bs raw xs (group : Group f),
  Represents g bs xs group → xs.length ≤ n → Removed n k g bs raw group

-- Insert between two values. Byte keys use a proper prefix on the
-- left, and fixed-width keys exercise little-endian numeric ordering.
def Examples :=
  ∀ cfg : Config,
    (∃ p : Place (wordKeys cfg) (wordKeys cfg) (bytes true (42 : BitVec 64)),
      PairChange true (42 : BitVec 64) (256 : BitVec 64) p [little 8 255] [little 8 257]) ∧
    (∃ p : Place (byteKeys cfg) (byteKeys cfg) (bytes false [42]),
      PairChange false [42] [1, 2] p [[1]] [[2]])

-- The split at the guard boundary must select the very same concrete
-- instance as the inner execution, including both Borrow arguments.
def BoundEdit (outer inner : Instance) (m op : Method) :=
  outer.method = m ∧ inner.method = op ∧ outer.targets[1]? = some (1, inner.name)

def LinkedEdits :=
  BoundEdit Mir.words226 Mir.words221 .groupInsert .groupInsertInner ∧
  BoundEdit Mir.slices226 Mir.slices221 .groupInsert .groupInsertInner ∧
  BoundEdit Mir.words225 Mir.words220 .groupRemove .groupRemoveInner ∧
  BoundEdit Mir.slices225 Mir.slices220 .groupRemove .groupRemoveInner

-- The public edit receipt names all branches, including the two
-- nonempty inline rebuilds and the byte-level storage transitions.
structure Edits : Prop where
  changes : Changes
  transitions : Transitions
  nested : NestedChanges
  inserts : Inserts
  removes : Removes

structure Law : Prop where
  linked : LinkedEdits
  examples : Examples
  frames : Frames
  edits : Edits
  clear : Clear
  rebuilds : Rebuilds
  reads : ∀ f (s : Snapshot f), Reads s
  removals : Removals

end TableProgress.Multi.Map
