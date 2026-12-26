-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.Tree

@[expose] public section

namespace Anneal.Redb

/-!
Byte decoder for redb c64caaa41b960e0daa5bb3e06e91f88387c39dda,
src/tree_store/btree_base.rs (LeafAccessor, BranchAccessor) and
src/tree_store/page_store/base.rs (PageNumber::from_le_bytes).
Offsets are absolute exclusive ends, in little endian. A fixed-width
column omits its offset table. Unused tail bytes in a page are allowed.
Checksum verification belongs to the store, before the tree is decoded.
-/

def readWord (raw : Bytes) (start size : Nat) : Option Nat :=
  if start + size ≤ raw.length then
    some (((raw.drop start).take size).foldr (fun b n => b.toNat + 256 * n) 0)
  else none

/-- Use the canonical serialized page number as the store key. Bits
40..58 are reserved. The index mask shrinks as the page order grows.
Thus different encodings of the same page cannot evade UniquePages. -/
def pageNumber (v : Nat) : PageNo :=
  let order := Nat.div v 576460752303423488
  let region := Nat.mod (Nat.div v 1048576) 1048576
  let index := Nat.mod v (Nat.div 1048575 (Nat.pow 2 order) + 1)
  order * 576460752303423488 + region * 1048576 + index

def readChildren (raw : Bytes) : Nat → Nat → Option (List PageNo)
  | 0, _ => some []
  | n + 1, pos =>
    match readWord raw pos 8, readChildren raw n (pos + 8) with
    | some v, some ps => some (pageNumber v :: ps)
    | _, _ => none

/-- Consume one column, retaining its end to locate the next column.
A repeated end describes an empty field. Reject a backwards end
before doing the subtraction, since natural subtraction saturates. -/
def readColumn (raw : Bytes) (width : Option Nat) :
    Nat → Nat → Nat → Option (List Bytes × Nat)
  | 0, _, start => some ([], start)
  | n + 1, table, start =>
    let stop := match width with
      | some w => some (start + w)
      | none => readWord raw table 4
    match stop with
    | none => none
    | some last =>
      if start ≤ last ∧ last ≤ raw.length then
        match readColumn raw width n (table + 4) last with
        | none => none
        | some (rest, finish) =>
          some (((raw.drop start).take (last - start)) :: rest, finish)
      else none

def decodePage (fmt : Layout) (raw : Bytes) : Option Page :=
  match readWord raw 0 1, readWord raw 2 2 with
  | some 1, some n =>
    let values := 4 + offsets fmt.keyWidth n
    let start := values + offsets fmt.valueWidth n
    match readColumn raw fmt.keyWidth n 4 start with
    | none => none
    | some (ks, last) =>
      match readColumn raw fmt.valueWidth n values last with
      | none => none
      | some (vs, _) => some (.leaf (ks.zip vs))
  | some 2, some n =>
    let children := 8 + 16 * (n + 1)
    let table := children + 8 * (n + 1)
    let start := table + offsets fmt.keyWidth n
    match readChildren raw (n + 1) children, readColumn raw fmt.keyWidth n table start with
    | some ps, some (ks, _) => some (.branch ps ks)
    | _, _ => none
  | _, _ => none

/-- The byte-level instance of the tree invariant. This connects the
abstract row proofs to a specific layout without assuming the captured
MIR implements the decoder. -/
abbrev ValidTree (fmt : Layout) := WellFormedTree fmt (decodePage fmt)

section Examples

def variableWidth : Layout := ⟨4096, by decide, none, none⟩
def fixed : Layout := ⟨4096, by decide, some 1, some 2⟩

theorem decode_fixed_leaf :
    decodePage fixed [1,0,2,0, 3,5, 7,8,9,10, 0] =
      some (.leaf [([3],[7,8]), ([5],[9,10])]) := rfl

theorem decode_variable_leaf :
    decodePage variableWidth [1,0,2,0, 21,0,0,0, 23,0,0,0, 23,0,0,0, 24,0,0,0,
                              3,5,6,9] = some (.leaf [([3],[]), ([5,6],[9])]) := rfl

theorem decode_branch :
    decodePage variableWidth ([2,0,1,0] ++ List.replicate 36 0 ++
      [3,0,0,0,0,0,0,0, 4,0,0,0,0,0,0,0, 61,0,0,0, 7]) =
      some (.branch [3,4] [[7]]) := rfl

theorem reject_bad_offsets :
    decodePage variableWidth [1,0,1,0, 13,0,0,0, 12,0,0,0, 5] = none ∧
    decodePage variableWidth [1,0,1,0, 13,0,0,0, 14,0,0,0, 5] = none ∧
    decodePage fixed [1,0,1,0, 3,7] = none := ⟨rfl, rfl, rfl⟩

end Examples

end Anneal.Redb
