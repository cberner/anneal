-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec

namespace Fields
open Spec

-- The size check matters even when an absent high byte would decode as
-- zero. A caller can use either the exact array or its little-endian value.
structure WordAt (page : Bytes) (pos size value : Nat) : Prop where
  bound : pos + size ≤ page.length
  fits : value < 256 ^ size
  bytes : (page.drop pos).take size = little size value
  read : readNat size (page.drop pos) = value

structure Header (page : Bytes) (tag : BitVec 8) (n : Nat) : Prop where
  length : page.length < 18446744073709551616
  kind : page.head? = some tag
  positive : 0 < n
  count : WordAt page 2 2 n

-- A zero-length field still has an exact location. In particular, an
-- empty slice past the page cannot satisfy both the size and bound.
structure Slice (page : Bytes) (start stop : Nat) (data : Bytes) : Prop where
  size : stop = start + data.length
  bound : stop ≤ page.length
  bytes : (page.drop start).take (stop - start) = data

-- Boundary i starts field i and, for i > 0, ends the preceding field.
-- A lookup needs only the layout parameters and at most one table slot.
def boundary (page : Bytes) (width : Option Nat) (table start : Nat) :
    Nat → Nat
  | 0 => start
  | i + 1 =>
    match width with
    | some w => start + w * (i + 1)
    | none => readNat 4 (page.drop (table + 4 * i))

-- The reference position depends only on the fields in logical order.
noncomputable def fieldPos (start : Nat) (xs : List Bytes) (i : Nat) : Nat :=
  start + (xs.take i).flatten.length

structure Column (page : Bytes) (width : Option Nat) (table start : Nat)
    (xs : List Bytes) : Prop where
  tableBound : table + offsetBytes xs.length width.isSome ≤ start
  dataBound : start + xs.flatten.length ≤ page.length
  fixedWidth : ∀ w, width = some w → w < 18446744073709551616
  offset : width = none → ∀ i, i < xs.length →
    WordAt page (table + 4 * i) 4 (fieldPos start xs (i + 1))
  locate : ∀ i, i ≤ xs.length →
    boundary page width table start i = fieldPos start xs i
  field : ∀ i (hi : i < xs.length),
    Slice page (boundary page width table start i)
      (boundary page width table start (i + 1)) (xs[i]'hi)

def valueTable (c : Config) (n : Nat) :=
  4 + offsetBytes n c.keyWidth.isSome

-- The last key boundary also locates the values when key sizes vary.
def valueStart (c : Config) (page : Bytes) (n : Nat) :=
  boundary page c.keyWidth 4 (keyStart c n) n

structure LeafFields (c : Config) (page : Bytes) (xs : List Entry) : Prop where
  header : Header page 1 xs.length
  keys : Column page c.keyWidth 4 (keyStart c xs.length) (xs.map Prod.fst)
  values : Column page c.valueWidth (valueTable c xs.length)
    (valueStart c page xs.length) (xs.map Prod.snd)

def checksumPos (i : Nat) := 8 + 16 * i
def childPos (n i : Nat) := 8 + 16 * (n + 1) + 8 * i
def branchTable (n : Nat) := 8 + 24 * (n + 1)

def branchKeyStart (c : Config) (n : Nat) :=
  branchTable n + offsetBytes n c.keyWidth.isSome

-- The branch image constrains the location of the sums. Their contents
-- are arbitrary, so the reference is the corresponding word of that array.
def checksums (used : Bytes) (n : Nat) :=
  (used.drop 8).take (16 * (n + 1))

structure ChildAt (page : Bytes) (n i : Nat) (child : Page) : Prop where
  bound : childPos n i + 8 ≤ page.length
  bytes : (page.drop (childPos n i)).take 8 = child.encode
  read : readNumber (page.drop (childPos n i)) = child

structure BranchFields (c : Config) (page used : Bytes) (ps : List Page)
    (ks : List Bytes) : Prop where
  header : Header page 2 ks.length
  count : ps.length = ks.length + 1
  keys : Column page c.keyWidth (branchTable ks.length)
    (branchKeyStart c ks.length) ks
  sums : (checksums used ks.length).length = 16 * (ks.length + 1)
  checksum : ∀ i, i ≤ ks.length → WordAt page (checksumPos i) 16
    (readNat 16 ((checksums used ks.length).drop (16 * i)))
  child : ∀ i, i ≤ ks.length → ∃ q,
    ps[i]? = some q ∧ ChildAt page ks.length i q

-- Reading fields needs no comparison or ordering premise. The count
-- limits and nonemptiness here already hold for every Spec.leaf.
def LeafFieldLaw : Prop :=
  ∀ c s p xs, placed c s p xs → xs ≠ [] → xs.length < 65536 →
    ∃ page, s p = some page ∧ LeafFields c page xs

def BranchFieldLaw : Prop :=
  ∀ c s p ps ks used, branch c s p ps ks used → (∀ q, q ∈ ps → q.valid) →
    ∃ page, s p = some page ∧ BranchFields c page used ps ks

end Fields
