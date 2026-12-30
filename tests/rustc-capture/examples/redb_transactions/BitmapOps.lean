-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AllocatorCalls
import ControllerRun
import Buddy

namespace MVCC.BitmapOps
open Flow MirEvidenceBitmapMir

-- Interpret a u64 by its 64 bits. In the bitmap, *unset* means free.
-- A leaf plane is indexed by word number. A region and order select a
-- plane. Outside the file or a valid order the unused bits are set.
abbrev Word := Nat → Bool
abbrev Plane := Nat → Word
abbrev Grid := Nat → Nat → Plane

def atBit (leaf : Plane) (i : Nat) := leaf (i / 64) (i % 64)

def used (a : Grid) (p : M1.Page) := atBit (a p.region p.order) p.index

-- Count low ones until the first zero, or exhaust this word. All calls
-- from find_first_unset start at a multiple of 64, making the low mask
-- zero. No assumption about the accuracy of an internal node is needed
-- to justify a hit. A failed unwrap cannot issue a page.
def trailing (w : Word) (i : Nat) : Nat → Nat
  | 0 => i
  | k + 1 => if w i then trailing w (i + 1) k else i

def choice (i : Nat) :=
  match MirView.fetch body_firstBit 12 with
  | some ⟨[.dead 51, .mention ⟨50, []⟩], .switch (.copy ⟨50, []⟩) arms other⟩ =>
    some (select i other arms)
  | _ => none

def indexMask :=
  Value.field (.op "SubWithOverflow"
    [.op "Shl" [.lit 1, .field (.result 7) 1], .lit 1]) 0

def found :=
  Value.field (.op "SubWithOverflow"
    [.field (.op "AddWithOverflow" [.input 2, .result 11]) 0, .result 16]) 0

-- Check the two successor paths of the trailing_ones switch. Its
-- otherwise arm has one representative. The discriminator itself
-- is the actual count, used by choice and in the returned index.
def logs (b : MirView.Body) (ds sites : List Nat) :=
  (MirView.trace b ds).map (List.filter (focus sites))

def Search :=
  logs body_firstBit [1, 1] [] = some [.returned nothing] ∧
  logs body_firstBit [1, 0, 64] [] = some [.returned nothing] ∧
  logs body_firstBit [1, 0, 0] [7, 10, 11, 15, 16] = some [
    .call 7 BitmapMir.bitIndex.path [.input 2],
    .call 10 "core::ops::Index::index" [member 1 1, field 7 0],
    .call 11 "core::num::<impl u64>::trailing_ones"
      [.op "BitOr" [.result 10, indexMask]],
    .call 15 "core::convert::TryFrom::try_from" [field 7 1],
    .call 16 "core::result::Result::<T, E>::unwrap" [.result 15],
    .returned (just found)] ∧
  (MirView.slice body_findBit 0 4 [1]).map (List.filter (focus [0, 1])) = some [
    .call 0 BitmapMir.level.path [.input 1, .lit 0],
    .call 1 BitmapMir.firstBit.path [.result 0, .lit 0, .lit 64], .stopped 4] ∧
  (MirView.turn body_findBit 4 [1]).map (List.filter (focus [9, 11, 12])) =
    let entry := Value.field (.op "MulWithOverflow" [.input 7, .lit 64]) 0
    let next := Value.field (.op "AddWithOverflow" [.input 8, .lit 1]) 0
    some [.call 9 BitmapMir.level.path [.input 1, next],
      .call 11 BitmapMir.firstBit.path
        [.result 9, entry, .field (.op "AddWithOverflow" [entry, .lit 64]) 0],
      .call 12 "core::option::Option::<T>::unwrap" [.result 11], .stopped 4]

def fromWord (a : Plane) (base : Nat) :=
  let i := trailing (a base) 0 64
  match choice i with
  | some 13 => some (base * 64 + i)
  | _ => none

def descend (leaf : Plane) (q : Nat) : List Plane → Option Nat
  | [] => fromWord leaf q
  | upper :: rest => (fromWord upper q).bind fun n => descend leaf n rest

def locate (a : Grid) (p : M1.Page) (hints : List Plane) :=
  descend (a p.region p.order) 0 hints = some p.index

def cast (v : Value) := Value.op "Cast(IntToInt)" [v]

def Access :=
  logs body_bitIndex [] [] = some [.returned (pair
    (.op "Div" [cast (.input 1), .lit 64]) (.op "Rem" [cast (.input 1), .lit 64]))] ∧
  logs body_maskBit [] [] = some [.returned (.op "Shl" [.lit 1, cast (.input 1)])] ∧
  logs body_readWord [1] [1, 3, 4] = some [
    .call 1 BitmapMir.bitIndex.path [.input 2],
    .call 3 "core::ops::Index::index" [member 1 1, field 1 0],
    .call 4 BitmapMir.maskBit.path [field 1 1],
    .returned (.op "Ne" [.op "BitAnd" [.result 3, .result 4], .lit 0])] ∧
  logs body_putWord [1] [1, 3, 4, 5] = some [
    .call 1 BitmapMir.bitIndex.path [.input 2],
    .call 3 "core::ops::Index::index" [member 1 1, field 1 0],
    .call 4 BitmapMir.maskBit.path [field 1 1],
    .call 5 "core::ops::IndexMut::index_mut" [member 1 1, field 1 0],
    .store (.result 5) (.op "BitOr" [.result 3, .result 4]),
    .returned (.op "Eq" [.op "BitOr" [.result 3, .result 4],
      .name "core::num::<impl u64>::MAX"])] ∧
  logs body_clearWord [1] [1, 6, 7] = some [
    .call 1 BitmapMir.bitIndex.path [.input 2],
    .call 6 BitmapMir.maskBit.path [field 1 1],
    .call 7 "core::ops::IndexMut::index_mut" [member 1 1, field 1 0],
    .store (.result 7) (.op "BitAnd" [.result 7, .op "Not" [.result 6]]),
    .returned unit]

-- A set is a bitwise OR. A clear is AND with the complement. Both
-- stores are to the same word selected by data_index_of. Updates to
-- the upper levels are allowed to change the hints arbitrarily.
def edit (w : Word) (i : Nat) (set : Bool) : Word :=
  fun j => if set then w j || decide (j = i) else w j && !decide (j = i)

def put (a : Grid) (p : M1.Page) (set : Bool) : Grid :=
  fun r d q =>
    let w := a r d q
    if r = p.region ∧ d = p.order ∧ q = p.index / 64 then
      edit w (p.index % 64) set
    else w

def Law :=
  Search ∧ Access ∧
  (∀ i, i < 64 → choice i = some 13) ∧ choice 64 = some 14 ∧
  ∀ a p, (∀ hints, locate a p hints → used a p = false) ∧
    ∀ set, used (put a p set) p = set ∧
      ∀ b, b ≠ p → used (put a p set) b = used a b

end MVCC.BitmapOps
