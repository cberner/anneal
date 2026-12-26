-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec

namespace LeafBuild
open Spec

-- Byte model for RawLeafBuilder in redb's tree_store/btree_base.rs at
-- 9203dbccaaf0021baab2898820f32888c4120197. The value budget records the
-- caller's sizing calculation. The builder needs only the key budget to
-- locate the values. The debug flag controls offset poisoning in new.
structure Layout where
  config : Config
  count : Nat
  keyBytes : Nat
  valueBytes : Nat
  debug : Bool

structure Column where
  width : Option Nat
  skip : Nat
  base : Nat
  bytes : Nat

def Layout.keys (l : Layout) : Column :=
  ⟨l.config.keyWidth, 0, keyStart l.config l.count, l.keyBytes⟩

def Layout.values (l : Layout) : Column :=
  ⟨l.config.valueWidth, offsetBytes l.count l.config.keyWidth.isSome,
    l.keys.base + l.keyBytes, l.valueBytes⟩

def Layout.size (l : Layout) := l.values.base + l.valueBytes

-- All offsets are absolute. The value table skips the whole key table,
-- including slots whose keys the caller has yet to append.
def Column.slot (a : Column) (i : Nat) := 4 + 4 * i + a.skip

def Column.endAt (a : Column) (page : Bytes) (i : Nat) : Nat :=
  match a.width with
  | some w => a.base + w * (i + 1)
  | none => readNat 4 (page.drop (a.slot i))

def Column.cursor (a : Column) (page : Bytes) : Nat → Nat
  | 0 => a.base
  | i + 1 => a.endAt page i

def write (page : Bytes) (pos : Nat) (data : Bytes) : Bytes :=
  page.take pos ++ data ++ page.drop (pos + data.length)

structure State where
  page : Bytes
  written : Nat

def Layout.header (l : Layout) (old : Bytes) :=
  write (write old 0 [1]) 2 (little 2 l.count)

def Layout.poison (l : Layout) : Bytes :=
  List.replicate (offsetBytes l.count l.config.keyWidth.isSome +
    offsetBytes l.count l.config.valueWidth.isSome) 255

def Layout.new (l : Layout) (old : Bytes) : State :=
  let header := l.header old
  ⟨if l.debug then write header 4 l.poison else header, 0⟩

def Column.mark (a : Column) (page : Bytes) (i stop : Nat) :=
  if a.width.isSome then page else write page (a.slot i) (little 4 stop)

def Column.emit (a : Column) (page : Bytes) (i pos : Nat) (x : Bytes) :=
  write (a.mark page i (pos + x.length)) pos x

-- Both starts come from the old page. Read the preceding little-endian
-- endpoints when the widths vary, even for a zero-length item.
def Layout.append (l : Layout) (s : State) (e : Entry) : State :=
  let i := s.written
  let k := l.keys.cursor s.page i
  let v := l.values.cursor s.page i
  let page := l.keys.emit s.page i k e.1
  ⟨l.values.emit page i v e.2, i + 1⟩

def Layout.build (l : Layout) (old : Bytes) (xs : List Entry) :=
  xs.foldl l.append (l.new old)

-- Nonempty because normal Drop reads the last key. A variable column's
-- final absolute end must fit u32. Only a fixed column needs a common
-- width. Capacity refers to the actual allocation, which may exceed one
-- base page for a single large entry.
structure Sized (l : Layout) (old : Bytes) (xs : List Entry) : Prop where
  nonempty : xs ≠ []
  count : xs.length = l.count
  narrow : l.count < 65536
  keys : (xs.map Prod.fst).flatten.length = l.keyBytes
  values : (xs.map Prod.snd).flatten.length = l.valueBytes
  keyFits : fitsColumn l.config.keyWidth l.keys.base (xs.map Prod.fst)
  valueFits : fitsColumn l.config.valueWidth l.values.base (xs.map Prod.snd)
  capacity : leafSize l.config xs ≤ old.length

-- The snapshot is independent of the sequence of writes. Four reservations
-- hold separate prefixes. Each unwritten suffix still contains the bytes
-- from new, including any debug poison. Padding and tail always survive.
def overlay (reserved filled : Bytes) := filled ++ reserved.drop filled.length

def Column.table (a : Column) (l : Layout) (old : Bytes) : Bytes :=
  let len := offsetBytes l.count a.width.isSome
  if l.debug then List.replicate len 255 else (old.drop (4 + a.skip)).take len

def Column.data (a : Column) (old : Bytes) :=
  (old.drop a.base).take a.bytes

def pad (old : Bytes) := (old.drop 1).headD 0

noncomputable def snapshot (l : Layout) (old : Bytes) (done : List Entry) :=
  let ks := done.map Prod.fst
  let vs := done.map Prod.snd
  [1, pad old] ++ little 2 l.count ++
    overlay (l.keys.table l old) (offsets l.keys.width l.keys.base ks) ++
    overlay (l.values.table l old) (offsets l.values.width l.values.base vs) ++
    overlay (l.keys.data old) ks.flatten ++
    overlay (l.values.data old) vs.flatten ++ old.drop l.size

-- Arithmetic bounds are relative to the input count and slice length.
-- Thus they apply at any usize width representing both. Only the count
-- and the variable-width ends need narrower wire representations.
structure WriteOK (page : Bytes) (pos : Nat) (data : Bytes) : Prop where
  bound : pos + data.length ≤ page.length
  slice : ((page.drop pos).take data.length).length = data.length
  length : (write page pos data).length = page.length
  copied : ((write page pos data).drop pos).take data.length = data

structure StartOK (l : Layout) (old : Bytes) (xs : List Entry) : Prop where
  count : 0 < l.count ∧ l.count < 65536
  tables : 4 ≤ l.keys.base ∧ l.keys.base ≤ l.values.base
  size : l.size = leafSize l.config xs
  capacity : l.size ≤ old.length
  tag : WriteOK old 0 [1]
  header : WriteOK (write old 0 [1]) 2 (little 2 l.count)
  poison : l.debug = true → WriteOK (l.header old) 4 l.poison

def Room (a : Column) (n i pos : Nat) (x : Bytes) : Prop :=
  a.base ≤ pos ∧ pos + x.length ≤ a.base + a.bytes ∧
  match a.width with
  | some w => w = x.length ∧ w * (i + 1) ≤ a.bytes
  | none => a.slot i + 4 ≤ 4 + a.skip + 4 * n ∧
    4 + a.skip + 4 * n ≤ a.base ∧ pos + x.length < 4294967296

noncomputable def Column.pos (a : Column) (xs : List Bytes) (i : Nat) :=
  a.base + (xs.take i).flatten.length

-- The endpoint at i is also the cursor for i+1. Equal adjacent endpoints
-- are legal. Require actual bytes at each slot and payload position, even
-- when there are more writes to come.
structure Indexed (a : Column) (n : Nat) (page : Bytes) (xs : List Bytes) :
    Prop where
  budget : a.base + a.bytes ≤ page.length
  cursor : ∀ i, i ≤ xs.length → a.cursor page i = a.pos xs i
  monotone : ∀ i j, i ≤ j → j < xs.length →
    a.endAt page i ≤ a.endAt page j
  item : ∀ i x, xs[i]? = some x →
    let start := a.pos xs i
    let stop := start + x.length
    Room a n i start x ∧ a.endAt page i = stop ∧
    (page.drop start).take x.length = x ∧
    (a.width = none → (page.drop (a.slot i)).take 4 = little 4 stop ∧
      readNat 4 (page.drop (a.slot i)) = stop)

structure Prefix (l : Layout) (old : Bytes) (done : List Entry) (s : State) :
    Prop where
  count : s.written = done.length
  length : s.page.length = old.length
  bytes : s.page = snapshot l old done
  header : readNat 2 (s.page.drop 2) = l.count
  keys : Indexed l.keys l.count s.page (done.map Prod.fst)
  values : Indexed l.values l.count s.page (done.map Prod.snd)

def EmitOK (a : Column) (page : Bytes) (i pos : Nat) (x : Bytes) : Prop :=
  let stop := pos + x.length
  (a.width = none → WriteOK page (a.slot i) (little 4 stop)) ∧
  WriteOK (a.mark page i stop) pos x

def AppendOK (l : Layout) (s : State) (e : Entry) : Prop :=
  let i := s.written
  let k := l.keys.cursor s.page i
  let v := l.values.cursor s.page i
  i + 1 ≤ l.count ∧ Room l.keys l.count i k e.1 ∧
  Room l.values l.count i v e.2 ∧
  k + e.1.length - l.keys.base ≤ l.keyBytes ∧
  EmitOK l.keys s.page i k e.1 ∧
  EmitOK l.values (l.keys.emit s.page i k e.1) i v e.2

-- Drop checks the count and the final key end on the normal return path.
-- A store that records the resulting page at a valid allocation can use
-- placed directly. Key order is only needed to conclude leaf.
structure Finished (l : Layout) (old : Bytes) (xs : List Entry) (s : State) :
    Prop where
  count : s.written = l.count
  last : 0 < l.count ∧ l.keys.endAt s.page (l.count - 1) = l.values.base
  bytes : s.page =
    image l.config (pad old) xs ++ old.drop (leafSize l.config xs)
  store : ∀ (db : Store) (p : Page), p.valid → 0 < l.config.pageSize →
    old.length = l.config.pageSize * 2 ^ p.order →
    old.length < 18446744073709551616 → db p = some s.page →
    placed l.config db p xs ∧ (ordered l.config xs →
      leaf l.config db p xs ∧ readPage l.config db p = some (.leaf xs))

def BuildLaw : Prop :=
  ∀ l old xs, Sized l old xs →
    StartOK l old xs ∧
    (∀ done rest, xs = done ++ rest →
      Prefix l old done (l.build old done)) ∧
    (∀ done e rest s, xs = done ++ e :: rest → Prefix l old done s →
      AppendOK l s e ∧ Prefix l old (done ++ [e]) (l.append s e)) ∧
    Finished l old xs (l.build old xs)

end LeafBuild
