-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import Pages

namespace MVCC.TableBytes
open Spec

-- A Blob contains exactly the bytes used by the page service. M3
-- exposes the individual bits. There is no text conversion or padding.
def encode (xs : Blob) : Bytes := xs.map UInt8.toBitVec
def decode (xs : Bytes) : Blob := xs.map UInt8.ofBitVec
def entry (e : Spec.Entry) : Blob × Blob := (decode e.1, decode e.2)

def number (p : Page) := p.index + 1048576 * p.region + 576460752303423488 * p.order

def atPage (n : Nat) : Page :=
  let p := Pages.page n
  ⟨p.region, p.index, p.order⟩

def store (s : MVCC.Store) : Spec.Store := fun p => (s (number p)).map encode

def header (p : Page) (sum count : Nat) : TreeRoot := ⟨number p, sum, count⟩

-- The normal &[u8] to &[u8] table written by InternalTableDefinition
-- uses two variable widths, alignment one and two identical type names.
-- In the current format the name starts with TypeClassification::Internal.
def typeName : Bytes := [1, 38, 91, 117, 56, 93]
def schema : Bytes :=
  little 5 0 ++ little 5 0 ++ little 4 1 ++ little 4 1 ++
    little 4 typeName.length ++ typeName ++ typeName

-- The serialized table length and the count inside a BtreeHeader are
-- separate fields. ReadTransaction::open_table returns the latter.
def record (n : Nat) (slot : Bytes) : Bytes := 3 :: (little 8 n ++ slot ++ schema)

def empty : Bytes := record 0 (0 :: little 32 0)
def live (n : Nat) (p : Page) (sum count : Nat) : Bytes :=
  record n (1 :: (p.encode ++ little 16 sum ++ little 8 count))

def read (raw : Bytes) : Option Root :=
  if raw.headD 0 = 3 ∧ raw.drop 42 = schema then
    let slot := raw.drop 9
    if slot.headD 0 = 0 then some none
    else some (some (header (readNumber slot.tail)
      (readNat 16 (slot.drop 9)) (readNat 8 (slot.drop 25))))
  else none

def Law :=
  (∀ xs, decode (encode xs) = xs) ∧ (∀ xs, encode (decode xs) = xs) ∧
    (∀ p : Page, p.valid → atPage (number p) = p) ∧
    (∀ p q : Page, p.valid → q.valid →
      (Pages.Separate (number p) (number q) ↔ separate p q)) ∧
    read empty = some none ∧
    ∀ n (p : Page) sum count, p.valid → sum < 2 ^ 128 → count < 2 ^ 64 →
      read (live n p sum count) = some (some (header p sum count))

end MVCC.TableBytes
