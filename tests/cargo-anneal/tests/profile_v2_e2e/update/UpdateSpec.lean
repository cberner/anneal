-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec

namespace Update
open Spec

-- An empty table has no root and contains no rows. A live root is
-- anchored in the byte store by the structural invariant.
noncomputable def rows (t : Option View) := contents t.toList

def Valid (c : Config) (s : Store) (h : Nat) : Option View → Prop
  | none => h = 0
  | some v => WellFormedTree c s h v

-- A nonempty table justifies the update with a walk of the old
-- tree. The empty case does no page reads. In either case, the
-- certificate must account for all the bytes needed to decode the
-- new map, including a new root or the loss of the last leaf.
def Search (c : Config) (cmp : Compare) (s : Store) (h : Nat)
    (q : Bytes) (value prior : Option Bytes) (ys : List Entry) :
    Option View → Prop
  | none => prior = none ∧ ys = changeValue q value []
  | some t => ∃ path, Walk c s cmp q value h t path prior ys ∧
      seek c s cmp q (h + 1) t.root = some (path, prior)

structure Change (c : Config) (cmp : Compare) (s : Store) (h : Nat)
    (t : Option View) (q : Bytes) (value prior : Option Bytes)
    (db : Store) (level : Nat) (root : Option View) : Prop where
  valid : Valid c db level root
  search : Search c cmp s h q value prior (rows root) t
  writes : Rebuild c s db level (rows root) root.toList
  old : lookup q (rows t) = prior
  exactRows : rows root = edit cmp q value (rows t)
  length : (rows root).length + prior.toList.length =
    (rows t).length + value.toList.length
  current : lookup q (rows root) = value
  others : ∀ x, x ≠ q → lookup x (rows root) = lookup x (rows t)
  read : ∀ x, readKey c db cmp (level + 1) (root.map View.root) x =
    some (if x = q then value else lookup x (rows t))

end Update
