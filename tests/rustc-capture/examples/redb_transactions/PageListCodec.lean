-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BitmapOps
import Extraction

namespace MVCC.PageListCodec
open Flow MirEvidenceBitmapMir BitmapOps

def sizeOf (i : Nat) := Event.call i "core::mem::size_of" []

def start := [
  sizeOf 0, .call 1 "core::slice::<impl [T]>::get"
    [member 1 0, .op "core::ops::RangeTo" [.result 0]],
  .call 2 "core::option::Option::<T>::map"
    [.result 1, .op body_listCount.func.path []],
  .call 3 "core::option::Option::<T>::and_then"
    [.result 2, .op body_listRange.func.path [member 1 0]]]

def Iterator :=
  MirView.trace body_pageList [0] = some (start ++ [arm 3 0,
    .call 5 "error::StorageError::unreachable" [.name "\"Truncated free page list\""],
    err (.result 5)]) ∧
  MirView.trace body_pageList [1] = some (start ++ [arm 3 1,
    .call 7 body_width.func.path [],
    .call 8 "core::slice::<impl [T]>::chunks_exact" [payload 3, .result 7],
    .call 9 "core::iter::Iterator::map" [.result 8, .op body_listEntry.func.path []],
    ok (.result 9)]) ∧
  MirView.trace body_listCount [] = some [
    .call 0 "core::convert::TryInto::try_into" [.input 2], unwrap 1 0,
    .call 2 "core::num::<impl u16>::from_le_bytes" [.result 1],
    .call 3 "core::convert::From::from" [.result 2], .returned (.result 3)] ∧
  MirView.trace body_listRange [] = some [sizeOf 0,
    .call 1 body_bytesNeeded.func.path [.input 2],
    .call 2 "core::slice::<impl [T]>::get"
      [member 1 0, .op "core::ops::Range" [.result 0, .result 1]],
    .returned (.result 2)] ∧
  MirView.trace body_listEntry [] = some [
    .call 0 "core::convert::TryInto::try_into" [.input 2], unwrap 1 0,
    .call 2 body_pageId.func.path [.result 1], .returned (.result 2)]

def shift (x : Value) (k : Nat) := Value.op "Shr" [x, .lit k]

def Fields :=
  MirView.trace body_width [] = some [.returned (.lit 8)] ∧
  (let blocks := Value.op "MulWithOverflow" [.result 0, .input 1]
   let endPos := Value.op "AddWithOverflow" [.lit 2, .field blocks 0]
   MirView.trace body_bytesNeeded [] = some [.call 0 body_width.func.path [],
     .check (.field blocks 1) false, .check (.field endPos 1) false,
     .returned (.field endPos 0)]) ∧
  (let word := Value.result 0
   let order := cast (shift word 59)
   let region := cast (.op "BitAnd" [shift word 20, .lit 1048575])
   logs body_pageId [] [0, 3, 4] = some [
     .call 0 "core::num::<impl u64>::from_le_bytes" [.input 1],
     .call 3 "core::convert::TryFrom::try_from"
       [.op "BitAnd" [word, .op "Shr" [.lit 1048575, order]]],
     unwrap 4 3, .returned (.op "tree_store::page_store::base::PageNumber"
       [region, .result 4, order])])

-- Reuse M1's little-endian reader, but only after checking that the
-- entire declared slice is present. Ignore unused space after it.
def word (width : Nat) (bs : Blob) := M1.readNat width (bs.map UInt8.toBitVec)

def normalize (n : Nat) :=
  let order := n >>> 59
  let region := (n >>> 20) &&& 1048575
  let index := n &&& (1048575 >>> order)
  order * 576460752303423488 + region * 1048576 + index

def chunks : Nat → Blob → List Nat
  | 0, _ => []
  | count + 1, bs => normalize (word 8 bs) :: chunks count (bs.drop 8)

def pages (bs : Blob) : Option (List Nat) :=
  let n := word 2 bs
  if 2 + 8 * n ≤ bs.length then some (chunks n (bs.drop 2)) else none

def stored (key value : Blob) : Option Isolation.Driver.Row :=
  if key.length = 16 then
    (pages value).map fun xs => ⟨⟨word 8 key, word 8 (key.drop 8)⟩, xs⟩
  else none

def Law :=
  Iterator ∧ Fields ∧ TableCode.Keys ∧
  (∀ n, normalize n = Pages.canonical n) ∧
  (∀ count bs, (chunks count bs).length = count ∧
    ∀ i, i < count → (chunks count bs)[i]? =
      some (Pages.canonical (word 8 (bs.drop (8 * i))))) ∧
  ∀ bs, (pages bs = none ↔ bs.length < 2 + 8 * word 2 bs) ∧
    ∀ xs, pages bs = some xs →
      xs.length = word 2 bs ∧ 2 + 8 * xs.length ≤ bs.length

end MVCC.PageListCodec
