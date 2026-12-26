-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec

namespace BranchBuild
open Spec

def checksumAt (i : Nat) := 8 + 16 * i
def pointerAt (n i : Nat) := checksumAt (n + 1) + 8 * i
def endAt (n i : Nat) := 8 + 24 * (n + 1) + 4 * i

def dataStart (width : Option Nat) (n : Nat) :=
  8 + 24 * (n + 1) + offsetBytes n width.isSome

noncomputable def keyAt (width : Option Nat) (ks : List Bytes) (i : Nat) :=
  dataStart width ks.length + (ks.take i).flatten.length

noncomputable def size (width : Option Nat) (ks : List Bytes) :=
  branchSize ks.length ks.flatten.length width.isSome

-- Allocation supplies a buffer of the right size. Its contents are arbitrary.
def Ready (c : Config) (p : Page) (page : Bytes) (ps : List Page)
    (ks : List Bytes) : Prop :=
  p.valid ∧ 0 < c.pageSize ∧ page.length = c.pageSize * 2 ^ p.order ∧
    page.length < 18446744073709551616 ∧ size c.keyWidth ks ≤ page.length ∧
    ks ≠ [] ∧ ks.length < 65536 ∧ ps.length = ks.length + 1 ∧
    fitsColumn c.keyWidth (dataStart c.keyWidth ks.length) ks

def install (s : Store) (p : Page) (page : Bytes) : Store :=
  fun q => if q.region = p.region ∧ q.index = p.index ∧ q.order = p.order
    then some page else s q

-- A branch constrains the encoding but does not require the child numbers
-- themselves to be valid. Decoding them needs that additional premise.
def Readable (c : Config) (s : Store) (p : Page) (ps : List Page)
    (ks : List Bytes) (page : Bytes) : Prop :=
  branch c (install s p page) p ps ks (page.take (size c.keyWidth ks)) ∧
    ((∀ q, q ∈ ps → q.valid) →
      readPage c (install s p page) p = some (.branch ps ks))

-- Checksum values are inputs. The branch predicate constrains only the
-- total space they occupy.
abbrev Checksums := Nat → BitVec 128

def Built (c : Config) (s : Store) (p : Page) (ps : List Page)
    (ks : List Bytes) (sums : Checksums) (before after : Bytes) : Prop :=
  Readable c s p ps ks after ∧ after.length = before.length ∧
    after.drop (size c.keyWidth ks) = before.drop (size c.keyWidth ks) ∧
    ∀ i, i ≤ ks.length →
      readNat 16 (after.drop (checksumAt i)) = (sums i).toNat

def Replaced (c : Config) (s : Store) (p : Page) (ps : List Page)
    (ks : List Bytes) (i : Nat) (child : Page) (sum : BitVec 128)
    (before after : Bytes) : Prop :=
  Readable c s p (ps.set i child) ks after ∧ after.length = before.length ∧
    (after.drop (checksumAt i)).take 16 = little 16 sum.toNat ∧
    (after.drop (pointerAt ks.length i)).take 8 = child.encode ∧
    ∀ j, (j < checksumAt i ∨ checksumAt i + 16 ≤ j) →
      (j < pointerAt ks.length i ∨ pointerAt ks.length i + 8 ≤ j) →
      after[j]? = before[j]?

-- Consecutive regions share endpoints. The last child has index n, and
-- the exclusive end of the last key is the size from required_bytes.
def ChildBounds (n i : Nat) : Prop :=
  8 ≤ checksumAt i ∧ checksumAt i + 16 ≤ pointerAt n 0 ∧
    pointerAt n 0 ≤ pointerAt n i ∧ pointerAt n i + 8 ≤ endAt n 0

def KeyBounds (width : Option Nat) (ks : List Bytes) (i : Nat)
    (key : Bytes) : Prop :=
  let n := ks.length
  dataStart width n ≤ keyAt width ks i ∧
    keyAt width ks i + key.length = keyAt width ks (i + 1) ∧
    keyAt width ks (i + 1) ≤ size width ks ∧
    match width with
    | none => endAt n 0 ≤ endAt n i ∧
        endAt n i + 4 ≤ dataStart none n ∧
        keyAt none ks (i + 1) < 4294967296
    | some w => keyAt (some w) ks i = dataStart (some w) n + w * i ∧
        key.length = w

def Layout (width : Option Nat) (ks : List Bytes) (capacity : Nat) : Prop :=
  let n := ks.length
  0 < n ∧ n < 65536 ∧ n + 1 < 18446744073709551616 ∧
    endAt n 0 ≤ dataStart width n ∧
    keyAt width ks n = size width ks ∧
    size width ks ≤ capacity ∧ capacity < 18446744073709551616 ∧
    (∀ i, i ≤ n → ChildBounds n i) ∧
    (∀ i key, ks[i]? = some key → KeyBounds width ks i key) ∧
    ∀ i j, i < j →
      checksumAt i + 16 ≤ checksumAt j ∧
      pointerAt n i + 8 ≤ pointerAt n j ∧
      endAt n i + 4 ≤ endAt n j ∧
      keyAt width ks (i + 1) ≤ keyAt width ks j

def holds (page : Bytes) (pos : Nat) (data : Bytes) : Prop :=
  (page.drop pos).take data.length = data

def header (before : Bytes) (n : Nat) : Bytes :=
  [2, (before.drop 1).headD 0] ++ little 2 n ++ (before.drop 4).take 4

-- Each column has its own initialized prefix. The first child precedes
-- all keys, so after i keys there are i + 1 initialized child slots.
structure Prefix (width : Option Nat) (ps : List Page) (ks : List Bytes)
    (sums : Checksums) (before : Bytes) (i : Nat) (page : Bytes) : Prop where
  count : i ≤ ks.length
  capacity : page.length = before.length
  tail : page.drop (size width ks) = before.drop (size width ks)
  head : holds page 0 (header before ks.length)
  checksums : ∀ j, j ≤ i → holds page (checksumAt j) (little 16 (sums j).toNat)
  pointers : holds page (pointerAt ks.length 0)
    ((ps.take (i + 1)).flatMap Page.encode)
  table : holds page (endAt ks.length 0)
    (offsets width (dataStart width ks.length) (ks.take i))
  data : holds page (dataStart width ks.length) (ks.take i).flatten

-- Byte operations model the writes at their actual indices. Their bounds
-- are proof obligations independent of the total list operations.
def write (page : Bytes) (pos : Nat) (data : Bytes) : Bytes :=
  page.take pos ++ data ++ page.drop (pos + data.length)

def newPage (debug : Bool) (width : Option Nat) (n : Nat) (page : Bytes) :=
  let tagged := write (write page 0 [2]) 2 (little 2 n)
  if debug then
    let bytes := 8 * (n + 1) + offsetBytes n width.isSome
    write tagged (pointerAt n 0) (List.replicate bytes 255)
  else tagged

def writeChild (page : Bytes) (n i : Nat) (p : Page) (sum : BitVec 128) :=
  let page := write page (checksumAt i) (little 16 sum.toNat)
  write page (pointerAt n i) p.encode

-- The mutator obtains the key count from the page after the checksum write.
def writeChildPage (page : Bytes) (i : Nat) (p : Page) (sum : BitVec 128) :=
  let page := write page (checksumAt i) (little 16 sum.toNat)
  write page (pointerAt (readNat 2 (page.drop 2)) i) p.encode

def keyOffset (width : Option Nat) (n : Nat) (page : Bytes) : Nat → Nat
  | 0 => dataStart width n
  | j + 1 =>
    match width with
    | some w => dataStart width n + w * (j + 1)
    | none => readNat 4 (page.drop (endAt n j))

def writeNthKey (width : Option Nat) (n i : Nat) (page key : Bytes)
    (p : Page) (sum : BitVec 128) : Bytes :=
  let page := writeChild page n (i + 1) p sum
  let pos := keyOffset width n page i
  let page := match width with
    | none => write page (endAt n i) (little 4 (pos + key.length))
    | some _ => page
  write page pos key

-- Keep keys_written separate from the loop index so finalization checks
-- the count reached by successive writes. Missing inputs fail the build.
def buildThrough (debug : Bool) (width : Option Nat) (ps : List Page)
    (ks : List Bytes) (sums : Checksums) (page : Bytes) :
    Nat → Option (Nat × Bytes)
  | 0 =>
    match ps[0]? with
    | none => none
    | some p =>
      if 0 < ks.length ∧ ks.length < 65536 then
        let initial := newPage debug width ks.length page
        some (0, writeChild initial ks.length 0 p (sums 0))
      else none
  | i + 1 =>
    match buildThrough debug width ps ks sums page i, ks[i]?, ps[i + 1]? with
    | some (written, bs), some key, some p =>
      if i < ks.length ∧ i = written then
        some (written + 1,
          writeNthKey width ks.length i bs key p (sums (i + 1)))
      else none
    | _, _, _ => none

def build (debug : Bool) (width : Option Nat) (ps : List Page)
    (ks : List Bytes) (sums : Checksums) (page : Bytes) : Option Bytes :=
  match buildThrough debug width ps ks sums page ks.length with
  | none => none
  | some (written, bs) => if written = ks.length then some bs else none

def BuildLaw : Prop :=
  ∀ c p page ps ks, Ready c p page ps ks →
    Layout c.keyWidth ks page.length ∧
    ∀ debug sums,
      (∀ i, i ≤ ks.length → ∃ bs,
        buildThrough debug c.keyWidth ps ks sums page i = some (i, bs) ∧
        Prefix c.keyWidth ps ks sums page i bs) ∧
      ∀ s, ∃ bs, build debug c.keyWidth ps ks sums page = some bs ∧
        Built c s p ps ks sums page bs

def ReplaceLaw : Prop :=
  ∀ c s p ps ks used, branch c s p ps ks used →
    ∀ page, s p = some page →
      page.headD 0 = 2 ∧ readNat 2 (page.drop 2) = ks.length ∧
      Layout c.keyWidth ks page.length ∧
      ∀ i, i ≤ ks.length → ∀ child sum,
        Replaced c s p ps ks i child sum page
          (writeChildPage page i child sum)

end BranchBuild
