-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec

namespace LeafEdit
open Spec

-- A fixed-width column can accept only values of its declared width.
def accepts (width : Option Nat) (data : Bytes) : Prop :=
  ∀ w, width = some w → data.length = w

-- The two optional end tables grow by one slot apiece on insertion.
def extra (c : Config) : Nat :=
  offsetBytes 1 c.keyWidth.isSome + offsetBytes 1 c.valueWidth.isSome

def insertSpace (c : Config) (capacity used n : Nat) (k v : Bytes) : Prop :=
  let needed := used + extra c + k.length + v.length
  n < 65535 ∧ needed ≤ capacity ∧ needed < 4294967296

def replaceSpace (capacity used : Nat) (old v : Bytes) : Prop :=
  used + v.length ≤ capacity + old.length ∧
  used + v.length < 4294967296 + old.length

noncomputable def bytePos (base : Nat) (xs : List Bytes) (i : Nat) : Nat :=
  base + (xs.take i).flatten.length

noncomputable def valuePos (c : Config) (xs : List Entry) (i : Nat) : Nat :=
  bytePos (keyStart c xs.length + (xs.map Prod.fst).flatten.length)
    (xs.map Prod.snd) i

-- The caller keeps a guard into the value, so specify its precise range
-- in addition to the whole leaf. The tail beyond both images is untouched.
def Edited (c : Config) (p : Page) (before after : Bytes)
    (xs ys : List Entry) (i : Nat) (v : Bytes) : Prop :=
  after.length = before.length ∧
  after.take 2 = before.take 2 ∧
  after.drop (max (leafSize c xs) (leafSize c ys)) =
    before.drop (max (leafSize c xs) (leafSize c ys)) ∧
  readNat 2 (after.drop 2) = ys.length ∧
  valuePos c ys i + v.length ≤ after.length ∧
  (after.drop (valuePos c ys i)).take v.length = v ∧
  ∀ next : Store, next p = some after →
    leaf c next p ys ∧ readPage c next p = some (.leaf ys)

-- The gap requires only the order comparisons involving the incoming key.
def gap (c : Config) (l r : List Entry) (k : Bytes) : Prop :=
  (∀ e, e ∈ l → c.lt e.1 k) ∧ (∀ e, e ∈ r → c.lt k e.1)

def CanInsert (c : Config) (s : Store) (p : Page)
    (page : Bytes) (l r : List Entry) (k v : Bytes) : Prop :=
  leaf c s p (l ++ r) ∧ s p = some page ∧ gap c l r k ∧
  accepts c.keyWidth k ∧ accepts c.valueWidth v ∧
  insertSpace c page.length (leafSize c (l ++ r)) (l ++ r).length k v

def CanReplace (c : Config) (s : Store) (p : Page)
    (page : Bytes) (l r : List Entry) (k old v : Bytes) : Prop :=
  let xs := l ++ (k, old) :: r
  leaf c s p xs ∧ s p = some page ∧ accepts c.valueWidth v ∧
  replaceSpace page.length (leafSize c xs) old v

-- The byte operations below take their positions from the input page.
-- A failed bounds or conversion check yields none. The laws require some
-- output and characterize it by the independent row image in Spec.leaf.
abbrev Step := Bytes → Option Bytes

def count (page : Bytes) := readNat 2 (page.drop 2)

-- Boundary i is the start of row i, or the end of the column for i = n.
def boundary (width : Option Nat) (table base : Nat) (page : Bytes) :
    Nat → Nat
  | 0 => base
  | i + 1 =>
    match width with
    | some size => base + size * (i + 1)
    | none => readNat 4 (page.drop (table + 4 * i))

def valueTable (c : Config) (n : Nat) :=
  4 + offsetBytes n c.keyWidth.isSome

def keyAt (c : Config) (page : Bytes) (i : Nat) :=
  boundary c.keyWidth 4 (keyStart c (count page)) page i

def valueAt (c : Config) (page : Bytes) (i : Nat) :=
  boundary c.valueWidth (valueTable c (count page))
    (keyAt c page (count page)) page i

def total (c : Config) (page : Bytes) := valueAt c page (count page)

def delta (old new : Nat) : Int := Int.ofNat new - Int.ofNat old

-- The space checks use mathematical integers. Conversion to a target's
-- isize also requires that its range covers the relevant slice lengths
-- and offsets. The large-page policy is separate from byte capacity.
def sufficientReplace (c : Config) (i : Nat) (v page : Bytes) : Prop :=
  let used := total c page
  let old := valueAt c page (i + 1) - valueAt c page i
  used - old + v.length < 4294967296 ∧
    delta old v.length ≤ Int.ofNat (page.length - used)

def sufficientInsert (c : Config) (p : Page) (i : Nat) (k v page : Bytes) :
    Prop :=
  let used := total c page
  let growth := k.length + v.length + extra c
  count page < 65535 ∧ (0 < p.order → count page ≤ i) ∧
    used + growth < 4294967296 ∧ growth ≤ page.length - used

def write (page : Bytes) (pos : Nat) (data : Bytes) : Bytes :=
  page.take pos ++ data ++ page.drop (pos + data.length)

-- Read the source from the pre-move page, including when the ranges overlap.
def copyWithin (page : Bytes) (start stop dest : Nat) : Bytes :=
  write page dest ((page.drop start).take (stop - start))

-- Move a block and fill the gap immediately to its left. An absent slot
-- contributes an empty write. A shrinking replacement moves the block left.
def move (start stop dest : Nat) (data : Bytes) : Step := fun page =>
  if start ≤ stop ∧ stop ≤ page.length ∧ data.length ≤ dest ∧
      dest + (stop - start) ≤ page.length then
    some (write (copyWithin page start stop dest) (dest - data.length) data)
  else none

def updateEnd (width : Option Nat) (pos : Nat) (d : Int) : Step := fun page =>
  if width.isSome then some page
  else
    let x := Int.ofNat (readNat 4 (page.drop pos)) + d
    if pos + 4 ≤ page.length ∧ 0 ≤ x ∧ x < 4294967296 then
      some (write page pos (little 4 x.toNat))
    else none

def slot (width : Option Nat) := offsetBytes 1 width.isSome

-- Each iteration reads and updates the two slots of one old row before
-- advancing. Replacement disables the key update and starts at the hit.
def shift (kw vw : Option Nat) (dk dv : Int) : Nat → Nat → Nat → Step
  | 0, _, _ => some
  | n + 1, a, b => fun page =>
    ((updateEnd kw a dk page).bind (updateEnd vw b dv)).bind
      (shift kw vw dk dv n (a + slot kw) (b + slot vw))

def replace (c : Config) (i : Nat) (v : Bytes) : Step := fun page =>
  let n := count page
  let start := valueAt c page i
  let stop := valueAt c page (i + 1)
  let d := delta (stop - start) v.length
  let dest := Int.ofNat stop + d
  let b := valueTable c n + offsetBytes i c.valueWidth.isSome
  if i < n ∧ start ≤ stop ∧ 0 ≤ dest then
    (shift (some 0) c.valueWidth 0 d (n - i) 4 b page).bind
      (move stop (total c page) dest.toNat v)
  else none

def pointer (w : Option Nat) (pos : Nat) : Bytes :=
  if w.isSome then [] else little 4 pos

-- The four destinations are the source starts plus the bytes inserted
-- up to that block. The cursor equations relate them to the successive
-- subtractions in LeafMutator::insert.
def insertMoves (c : Config) (a b key value last : Nat) (k v : Bytes) :
    Step := fun page =>
  let ve := value + extra c + k.length + v.length
  let ke := key + extra c + k.length
  if ve < 4294967296 ∧ ke < 4294967296 then
    (((move value last ve v page).bind (move key value ke k)).bind
      (move b key (b + extra c) (pointer c.valueWidth ve))).bind
      (move a b (a + slot c.keyWidth) (pointer c.keyWidth ke))
  else none

def insert (c : Config) (i : Nat) (k v : Bytes) : Step := fun page =>
  let n := count page
  let a := 4 + offsetBytes i c.keyWidth.isSome
  let b := valueTable c n + offsetBytes i c.valueWidth.isSome
  let shifted := shift c.keyWidth c.valueWidth
  let d := extra c + k.length
  if i ≤ n ∧ n + 1 < 65536 ∧ 4 ≤ page.length then
    (((shifted (Int.ofNat (extra c)) (Int.ofNat d) i 4 (valueTable c n)
      page).bind (shifted (Int.ofNat d) (Int.ofNat (d + v.length))
        (n - i) a b)).map (fun bs => write bs 2 (little 2 (n + 1)))).bind
      (insertMoves c a b (keyAt c page i) (valueAt c page i)
        (total c page) k v)
  else none

-- On valid indices, these decisions must agree with row lengths alone.
def SpaceLaw : Prop :=
  (∀ c s p page l r k old v,
    let xs := l ++ (k, old) :: r
    leaf c s p xs → s p = some page →
    (sufficientReplace c l.length v page ↔
      replaceSpace page.length (leafSize c xs) old v)) ∧
  ∀ c s p page l r k v,
    let xs := l ++ r
    leaf c s p xs → s p = some page →
    (sufficientInsert c p l.length k v page ↔
      insertSpace c page.length (leafSize c xs) xs.length k v ∧
      (0 < p.order → r = []))

-- LeafPageMut::replace_value forwards to replace. Same-size changes of
-- dynamic collection headers need only the single value write.
def PatchLaw : Prop :=
  ∀ c s p page l r k old v,
    let xs := l ++ (k, old) :: r
    leaf c s p xs → s p = some page → v.length = old.length →
    let out := write page (valuePos c xs l.length) v
    replace c l.length v page = some out ∧
      Edited c p page out xs (l ++ (k, v) :: r) l.length v

def ReplaceLaw : Prop :=
  ∀ c s p page l r k old v, CanReplace c s p page l r k old v →
    ∃ out, replace c l.length v page = some out ∧
      Edited c p page out (l ++ (k, old) :: r) (l ++ (k, v) :: r) l.length v

def InsertLaw : Prop :=
  ∀ c s p page l r k v, CanInsert c s p page l r k v →
    ∃ out, insert c l.length k v page = some out ∧
      Edited c p page out (l ++ r) (l ++ (k, v) :: r) l.length v

end LeafEdit
