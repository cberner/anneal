-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
module
prelude
public import Init.NotationExtra
public import Init.Data.Nat.Bitwise.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Layout
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes
public import Trusted.MirSemantics.CoreContracts

/-!
# Sorting a Slice by an Integer Key

The meaning of `CoreCallOp.sliceSortByKey path`, which is a call of
`<[T]>::sort_unstable_by_key` with a closure that returns the integer at the
field path `path` of the element
(`library/core/src/slice/mod.rs:3196-3247`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "Sorts the slice in ascending order with a key extraction function,
> **without** preserving the initial order of equal elements."
> ...
> "sort::unstable::sort(self, &mut |a, b| f(a).lt(&f(b)));"

The closure only copies the key out of the element and `<` on integers is a
total order, so the call cannot panic, and how often it compares two elements
has no effect. "All original elements will remain in the slice".

The order of elements with equal keys is unspecified. A sort that has to order
two different elements with equal keys is therefore `.unsupported` here, and a
proof must show that this does not happen.
-/

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

variable [ByteOrder]
variable [tp : TargetLayoutProfile]

/-- The integer at the field path `path` of `v : ty`, as a rank in the order of
its type (`rangeRank`). -/
noncomputable def sortKeyRankV2 : List Nat → MirTy → Val → Option Nat
  | [], .int w s, .scalar k =>
    if IntWidth.beq k.width w && k.signed == s then some (rangeRank k) else none
  | i :: path, .struct_ _ tys, .tuple vs =>
    match getElem? tys i, getElem? vs i with
    | some ty, some v => sortKeyRankV2 path ty v
    | _, _ => none
  | _, _, _ => none

/-- Whether two byte lists are the same, including provenance. -/
noncomputable def sameAllocBytesV2 : List AllocByte → List AllocByte → Bool
  | [], [] => true
  | .uninit :: xs, .uninit :: ys => sameAllocBytesV2 xs ys
  | .init a none :: xs, .init b none :: ys =>
    Nat.beq a.toNat b.toNat && sameAllocBytesV2 xs ys
  | .init a (some p) :: xs, .init b (some q) :: ys =>
    Nat.beq a.toNat b.toNat && Nat.beq p q && sameAllocBytesV2 xs ys
  | _, _ => false

/-- The first `n` elements of type `elem` in `bytes`, each with the rank of its
key. An element must be stored as a typed copy stores it, with uninitialized
padding, also in a union (`copyUnionBytesV2`), and no provenance in an integer.
Any other element is `.unsupported`, even one without a valid value, because the
library moves some elements by a typed copy and others by a copy of their bytes
(`library/core/src/slice/sort/shared/smallsort.rs:550-557`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "let tmp = ManuallyDrop::new(tail.read());
> ...
>     ptr::copy_nonoverlapping(sift, gap_guard.dst, 1);" -/
noncomputable def sortEntriesV2 (elem : MirTy) (path : List Nat) (size : Nat) :
    Nat → List AllocByte → Except FaultKind (List (Nat × List AllocByte))
  | 0, _ => .ok []
  | n + 1, bytes =>
    match decodeValV2 profileV2TargetEndian elem (bytes.take size) with
    | .error _ | .ok none => .error .unsupported
    | .ok (some v) =>
      match sortKeyRankV2 path elem v,
          encodeValV2 profileV2TargetEndian elem v with
      | none, _ | _, .error _ => .error .unsupported
      | some rank, .ok stored =>
        if !sameAllocBytesV2 stored (bytes.take size) then
          .error .unsupported
        else
          match sortEntriesV2 elem path size n (bytes.drop size) with
          | .error k => .error k
          | .ok rest => .ok ((rank, stored) :: rest)

/-- Insert `e` into the sorted list of entries, before any entry of the same
rank. -/
noncomputable def insertSortEntryV2 (e : Nat × List AllocByte) :
    List (Nat × List AllocByte) → List (Nat × List AllocByte)
  | [] => [e]
  | x :: xs =>
    if Nat.ble e.1 x.1 then e :: x :: xs else x :: insertSortEntryV2 e xs

/-- The entries in ascending order of their ranks. -/
noncomputable def sortedEntriesV2 :
    List (Nat × List AllocByte) → List (Nat × List AllocByte)
  | [] => []
  | e :: es => insertSortEntryV2 e (sortedEntriesV2 es)

/-- Whether the sorted list has two different entries of the same rank. Entries
of the same rank are adjacent in it. -/
noncomputable def sortTieDiffersV2 : List (Nat × List AllocByte) → Bool
  | a :: b :: rest =>
    (Nat.beq a.1 b.1 && !sameAllocBytesV2 a.2 b.2) ||
      sortTieDiffersV2 (b :: rest)
  | _ => false

/-- Execute `CoreCallOp.sliceSortByKey path`. A slice of fewer than two elements
is left as it is, whatever its bytes are
(`library/core/src/slice/sort/unstable/mod.rs:34-36`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "if intrinsics::likely(len < 2) {
>     return;
> }"

Only a slice of zero-sized elements may have a pointer without an allocation.
The library leaves it as it is, too (lines 26-29 of the same file):

> "// Arrays of zero-sized types are always all-equal, and thus sorted.
> if T::IS_ZST {
>     return;
> }"

But no such element has an integer as its key, so capture lowers no such call,
and the step is unsupported. -/
noncomputable def execSliceSortByKey (m : MemoryState) (path : List Nat)
    (args : List (MirTy × Val)) (dstTy : MirTy) : CoreCallOutcome :=
  match args, dstTy with
  | [(.ref .mut (.slice elem), .slicePtr p len)], .unit =>
    match refValidInMem m .mut (.slice elem) (.slicePtr p len),
        layoutOfTyV2 elem with
    | .error k, _ => .fault k
    | _, none => .fault .unsupported
    | .ok (), some lay =>
      if Nat.blt len.toNat 2 then
        .ok .unit m
      else
        match p.allocId with
        | none => .fault .unsupported
        | some aid =>
          let place : MemPlace := ⟨aid, p.offsetBytes.toNat⟩
          match readBytes m place (len.toNat * lay.size) lay.alignLog2 with
          | .error k => .fault k
          | .ok bytes =>
            match sortEntriesV2 elem path lay.size len.toNat bytes with
            | .error k => .fault k
            | .ok entries =>
              let sorted := sortedEntriesV2 entries
              if sortTieDiffersV2 sorted then
                .fault .unsupported
              else
                match writeBytes m place lay.alignLog2
                    (sorted.flatMap (fun e => e.2)) with
                | .error k => .fault k
                | .ok m1 => .ok .unit m1
  | _, _ => .fault .unsupported

end Trusted.MirSemantics

end
