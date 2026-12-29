-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BitmapPool

namespace MVCC.BitmapPool.Client
open Buddy BitmapOps Pages

-- Taking and splitting an order-one block returns its left page.
-- Releasing the left page consumes the FREE right bit, then clears
-- the parent. A busy right bit rules that merge out.
def full : Grid := fun _ _ _ _ => true
def pair := whole 0 0 0
def initial := BitmapOps.put full pair false
def reserved := BitmapOps.put initial pair true
def split := BitmapOps.put reserved (page 1) false
def both := BitmapOps.put split (page 1) true

theorem roundTrip (s : Store) :
    Walk s initial [] split [page 0] ∧
    Walk s split [page 0] (BitmapOps.put both pair false) [] ∧
    used both (buddy (page 0)) ≠ false :=
  ⟨.next (.next .nil (.take (p := pair) (hints := []) rfl)) .split,
    .next (.next .nil (.merge rfl)) .give, by intro eq; cases eq⟩

-- Simply comparing unequal page numbers would permit the parent to
-- overwrite its left child. Refute that issue for *any* bitmap walk.
theorem busy (law : Law) (a : Arena) (bits : Grid) (size : Nat)
    (ok : Valid size a) (ls : Lists bits a.pool) (live : Live a.store 0)
    (b : Grid) (xs : Pool) : ¬Issue a bits 576460752303423488 b xs := by
  intro issue
  have sep := ((law.2 size a bits ok ls _ b xs).1 issue).2.1 0 live
  cases sep with
  | inl ne => exact ne rfl
  | inr h =>
    cases h with
    | inl lo => exact (by decide : ¬2 ≤ 0) lo
    | inr hi => exact (by decide : ¬1 ≤ 0) hi

end MVCC.BitmapPool.Client
