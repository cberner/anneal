-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec

namespace LeafErase
open Spec

-- Indices always refer to the original leaf. The empty selection preserves
-- every row. A singleton describes deletion by position.
def Legal (n : Nat) (indices : List Nat) : Prop :=
  indices.Pairwise (fun i j => i < j) ∧ ∀ i, i ∈ indices → i < n

def survivors (indices : List Nat) : Nat → List Entry → List Entry
  | _, [] => []
  | i, x :: xs =>
    if indices.contains i then survivors indices (i + 1) xs
    else x :: survivors indices (i + 1) xs

-- The caller can install the result in any store containing these bytes.
-- In btree_mutator.rs, plan_leaf_delete selects Delete at zero retained
-- pairs. Both delete_leaf_at_position and delete_leaf_indexes return
-- DeletedSubtree in that case. Only Rebuild can take the in-place path.
def Erased (c : Config) (p : Page) (xs : List Entry) (indices : List Nat)
    (page out : Bytes) : Prop :=
  let ys := survivors indices 0 xs
  ys.length + indices.length = xs.length ∧
  out.length = page.length ∧ out.take 2 = page.take 2 ∧
  out.drop (leafSize c xs) = page.drop (leafSize c xs) ∧
  readNat 2 (out.drop 2) = ys.length ∧
  ∀ (next : Store), next p = some out →
    placed c next p ys ∧ (indices.length < xs.length →
      leaf c next p ys ∧ readPage c next p = some (.leaf ys))

noncomputable def bytePos (base : Nat) (xs : List Bytes) (i : Nat) : Nat :=
  base + (xs.take i).flatten.length

def write (page : Bytes) (pos : Nat) (data : Bytes) : Bytes :=
  page.take pos ++ data ++ page.drop (pos + data.length)

def read (page : Bytes) (pos size : Nat) : Bytes :=
  (page.drop pos).take size

-- All ranges are half-open. A byte range may have length zero even when
-- the corresponding run of removed indices is nonempty.
structure Span where
  start : Nat
  stop : Nat

def CopySafe (page : Bytes) (src dst stop : Nat) : Prop :=
  dst ≤ src ∧ src ≤ stop ∧ stop ≤ page.length ∧
  dst + (stop - src) ≤ stop

def Copied (page out : Bytes) (src dst stop : Nat) : Prop :=
  CopySafe page src dst stop ∧
  out.length = page.length ∧ out.take dst = page.take dst ∧
  read out dst (stop - src) = read page src (stop - src) ∧
  out.drop (dst + (stop - src)) = page.drop (dst + (stop - src)) ∧
  out.drop stop = page.drop stop

def Span.len (s : Span) : Nat := s.stop - s.start

noncomputable def field (base : Nat) (xs : List Bytes) (i : Nat) : Span :=
  ⟨bytePos base xs i, bytePos base xs (i + 1)⟩

-- Each selected row contributes one range per column. An adjacent pair
-- retains two ranges, so the intervening copy can be empty.
structure Removal where
  index : Nat
  key : Span
  value : Span

noncomputable def ranges (k v i : Nat) (xs : List Entry)
    (indices : List Nat) : List Removal :=
  indices.map fun j =>
    ⟨j, field k (xs.map Prod.fst) (j - i), field v (xs.map Prod.snd) (j - i)⟩

noncomputable def valueStart (c : Config) (xs : List Entry) : Nat :=
  keyStart c xs.length + (xs.map Prod.fst).flatten.length

noncomputable def plan (c : Config) (xs : List Entry) (indices : List Nat) :=
  ranges (keyStart c xs.length) (valueStart c xs) 0 xs indices

def total (f : Removal → Span) : List Removal → Nat
  | [] => 0
  | d :: ds => (f d).len + total f ds

def stride (w : Option Nat) : Nat := if w.isSome then 0 else 4

def slot (w : Option Nat) (base i : Nat) : Nat := base + stride w * i

def valueTable (c : Config) (n : Nat) : Nat := slot c.keyWidth 4 n

def ptrBytes (c : Config) (m : Nat) : Nat :=
  (stride c.keyWidth + stride c.valueWidth) * m

-- Single deletion copies across two pointer holes even when they have zero
-- width. Bulk deletion skips the loop for a fixed-width column.
def slots (one : Bool) (w : Option Nat) (base : Nat)
    (ds : List Removal) : List Span :=
  if w.isSome && !one then [] else
    ds.map fun d =>
      let pos := slot w base d.index
      ⟨pos, pos + stride w⟩

def holes (one : Bool) (c : Config) (n : Nat) (ds : List Removal) :=
  slots one c.keyWidth 4 ds ++ slots one c.valueWidth (valueTable c n) ds ++
    ds.map Removal.key ++ ds.map Removal.value

-- A shift is a nonnegative amount to subtract from the absolute end read
-- at the old slot. Recording the amount leaves the new offset to be proved.
structure Shift where
  pos : Nat
  amount : Nat

def shifts (w : Option Nat) (base i amount : Nat) : List Shift :=
  if w.isSome then [] else [⟨slot w base i, amount⟩]

def nextRemoval (i : Nat) : List Removal → Option Removal
  | [] => none
  | d :: _ => if d.index = i then some d else none

-- The two running shifts include all removed pointer bytes. The value
-- shift also includes all removed key bytes, even those later in the scan.
def adjustments (c : Config) (vt : Nat) :
    Nat → Nat → List Removal → Nat → Nat → List Shift
  | 0, _, _, _, _ => []
  | n + 1, i, ds, dk, dv =>
    match nextRemoval i ds with
    | some d =>
      adjustments c vt n (i + 1) ds.tail (dk + d.key.len) (dv + d.value.len)
    | none =>
      shifts c.keyWidth 4 i dk ++ shifts c.valueWidth vt i dv ++
        adjustments c vt n (i + 1) ds dk dv

def updates (c : Config) (n : Nat) (ds : List Removal) : List Shift :=
  let pointers := ptrBytes c ds.length
  adjustments c (valueTable c n) n 0 ds pointers (pointers + total Removal.key ds)

def shiftEnd (page : Bytes) (s : Shift) : Bytes :=
  write page s.pos (little 4 (readNat 4 (page.drop s.pos) - s.amount))

def patch (page : Bytes) : List Shift → Bytes
  | [] => page
  | s :: ss => patch (shiftEnd page s) ss

def ShiftSafe (page : Bytes) (s : Shift) : Prop :=
  let old := readNat 4 (page.drop s.pos)
  let out := shiftEnd page s
  s.pos + 4 ≤ page.length ∧ s.amount ≤ old ∧ old < 4294967296 ∧
  readNat 4 (out.drop s.pos) + s.amount = old ∧
  out.length = page.length ∧ out.take s.pos = page.take s.pos ∧
  out.drop (s.pos + 4) = page.drop (s.pos + 4)

def UpdatesSafe (page : Bytes) : List Shift → Prop
  | [] => True
  | s :: ss => ShiftSafe page s ∧ UpdatesSafe (shiftEnd page s) ss

-- The source and destination may overlap within one move. The suffix
-- starting at stop contains all bytes that later moves can still read.
def move (page : Bytes) (src dst stop : Nat) : Bytes :=
  write page dst (read page src (stop - src))

def sweep (limit : Nat) (page : Bytes) (src dst : Nat) :
    List Span → Bytes × Nat
  | [] => (move page src dst limit, dst + (limit - src))
  | h :: hs =>
    sweep limit (move page src dst h.start) h.stop (dst + (h.start - src)) hs

def SweepSafe (limit : Nat) (page : Bytes) (src dst : Nat) :
    List Span → Prop
  | [] => Copied page (move page src dst limit) src dst limit
  | h :: hs =>
    Copied page (move page src dst h.start) src dst h.start ∧
    h.start ≤ h.stop ∧ h.stop ≤ limit ∧
    SweepSafe limit (move page src dst h.start) h.stop (dst + (h.start - src)) hs

def countWrite (page : Bytes) (n : Nat) : Bytes := write page 2 (little 2 n)

-- remove writes the count before the four moves. remove_index_ranges
-- writes it after compact_tail. No copy reads or writes the header.
def prepared (one : Bool) (c : Config) (n : Nat) (ds : List Removal)
    (page : Bytes) : Bytes :=
  let fixed := patch page (updates c n ds)
  if one then countWrite fixed (n - ds.length) else fixed

def compact (one : Bool) (c : Config) (n limit : Nat) (ds : List Removal)
    (page : Bytes) : Bytes × Nat :=
  sweep limit (prepared one c n ds page) 4 4 (holes one c n ds)

def removeRanges (one : Bool) (c : Config) (n limit : Nat) (ds : List Removal)
    (page : Bytes) : Bytes :=
  let moved := (compact one c n limit ds page).1
  if one then moved else countWrite moved (n - ds.length)

-- These are byte-level operations. A caller taking redb's in-place path
-- additionally needs a nonempty selection and at least one surviving row.
def Safe (one : Bool) (c : Config) (n limit : Nat) (ds : List Removal)
    (page : Bytes) : Prop :=
  ds.length ≤ n ∧ n < 65536 ∧ 4 ≤ limit ∧ limit ≤ page.length ∧
  UpdatesSafe page (updates c n ds) ∧
  SweepSafe limit (prepared one c n ds page) 4 4 (holes one c n ds) ∧
  (compact one c n limit ds page).2 + ptrBytes c ds.length +
    total Removal.key ds + total Removal.value ds = limit

def EraseLaw (one : Bool) (c : Config) (p : Page) (xs : List Entry)
    (indices : List Nat) (page : Bytes) : Prop :=
  let ds := plan c xs indices
  let limit := leafSize c xs
  Safe one c xs.length limit ds page ∧
  Erased c p xs indices page (removeRanges one c xs.length limit ds page)

-- A fixed-width accessor computes the boundary by multiplication. A
-- variable-width accessor must be able to read a full u32 slot and use
-- its value as an absolute end. Empty fields can share that end.
def Readable (page : Bytes) (w : Option Nat) (table base : Nat)
    (xs : List Bytes) : Prop :=
  (∀ i j, i ≤ j → bytePos base xs i ≤ bytePos base xs j) ∧
  ∀ i x, xs[i]? = some x →
    let r := field base xs i
    r.start + x.length = r.stop ∧ r.stop ≤ page.length ∧
    read page r.start r.len = x ∧
    match w with
    | some width => r.stop = base + width * (i + 1)
    | none =>
      let pos := slot none table i
      pos + 4 ≤ slot none table xs.length ∧ r.stop < 4294967296 ∧
      readNat 4 (page.drop pos) = r.stop

def Layout (c : Config) (xs : List Entry) (page : Bytes) : Prop :=
  let vt := valueTable c xs.length
  let k := keyStart c xs.length
  let v := valueStart c xs
  4 ≤ vt ∧ slot c.valueWidth vt xs.length = k ∧
  k ≤ v ∧ v ≤ leafSize c xs ∧ leafSize c xs ≤ page.length ∧
  Readable page c.keyWidth 4 k (xs.map Prod.fst) ∧
  Readable page c.valueWidth vt v (xs.map Prod.snd)

-- The two update loops skip the removed row. Four overlapping moves
-- close the holes in the pointer tables and the two data regions.
def TwoLoops (c : Config) (n : Nat) (d : Removal) : Prop :=
  let p := stride c.keyWidth + stride c.valueWidth
  let vt := valueTable c n
  updates c n [d] =
    adjustments c vt d.index 0 [] p (p + d.key.len) ++
    adjustments c vt (n - (d.index + 1)) (d.index + 1) []
      (p + d.key.len) (p + d.key.len + d.value.len)

def FourMoves (c : Config) (n limit : Nat)
    (page : Bytes) (d : Removal) : Prop :=
  let p := prepared true c n [d] page
  let vt := valueTable c n
  let dst := slot c.keyWidth 4 d.index
  let src := slot c.keyWidth 4 (d.index + 1)
  let vp := slot c.valueWidth vt d.index
  let afterV := slot c.valueWidth vt (d.index + 1)
  let p1 := move p src dst vp
  let dst1 := dst + (vp - src)
  let p2 := move p1 afterV dst1 d.key.start
  let dst2 := dst1 + (d.key.start - afterV)
  let p3 := move p2 d.key.stop dst2 d.value.start
  let dst3 := dst2 + (d.value.start - d.key.stop)
  let p4 := move p3 d.value.stop dst3 limit
  Copied p p1 src dst vp ∧
  Copied p1 p2 afterV dst1 d.key.start ∧
  Copied p2 p3 d.key.stop dst2 d.value.start ∧
  Copied p3 p4 d.value.stop dst3 limit ∧
  removeRanges true c n limit [d] page = p4

def Destinations (c : Config) (n : Nat) (d : Removal) : Prop :=
  let vt := valueTable c n
  let dst := slot c.keyWidth 4 d.index
  let src := slot c.keyWidth 4 (d.index + 1)
  let vp := slot c.valueWidth vt d.index
  let afterV := slot c.valueWidth vt (d.index + 1)
  let dst1 := dst + (vp - src)
  let dst2 := dst1 + (d.key.start - afterV)
  let dst3 := dst2 + (d.value.start - d.key.stop)
  dst1 = slot c.valueWidth (valueTable c (n - 1)) d.index ∧
  dst2 = keyStart c (n - 1) + (d.key.start - keyStart c n) ∧
  d.key.len ≤ d.value.start - keyStart c n ∧
  dst3 = keyStart c (n - 1) + (d.value.start - keyStart c n - d.key.len)

end LeafErase
