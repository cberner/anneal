-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetDifference

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

/-- Both column routines have the same control flow and different
endpoint callees. Nonempty inputs cannot take the early zero return. -/
theorem columnFromPositions [UnitEntry] {key : Bool} {fmt : Layout} {raw : Bytes} {n : Nat}
    {pos : Nat → Option Nat} (fits : raw.length < Retained.limit)
    (calls : Positions key fmt raw n pos) : Column (columnId key) fmt raw n pos := by
  intro s v t i j amount k page shared below range bound _ measure
  let ⟨x, y, endPos, startPos, le, limit, result⟩ := endpoints measure
  subst amount
  have small : j < Retained.limit :=
    Nat.lt_of_le_of_lt (Nat.le_trans bound page.header.fit) (by decide)
  let p : Pair := ⟨k,v,t,i,j⟩
  have posJ := Nat.lt_of_le_of_lt (Nat.zero_le i) range
  have prior : ∃ last, last < n ∧ j = last + 1 := by
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ posJ)
    | succ last => exact ⟨last, bound, rfl⟩
  let ⟨last, safe, eq⟩ := prior
  have endEq : pos (last + 1) = some x := by rw [← eq]; exact endPos
  let ref := page.header.ref shared
  let first := positive p key s small posJ
  let ⟨u, a, arg, ku, loan⟩ := inclusive p key ref small eq
  let ⟨z, top, kz⟩ := readEnd (p := p) calls (page.keep ku.toPreserve)
    (stillBelow ku below) safe fits endEq limit loan
  let mid := ku.trans kz
  let ⟨r, b, next, kr, loan'⟩ := prepareStart p key x (ref.keep mid.toPreserve)
    (Nat.lt_trans range small)
  let almost := mid.trans kr
  let ⟨q, bottom, kq⟩ := readStart (p := p) (x := x) calls (page.keep almost.toPreserve)
    (stillBelow almost below) (Nat.lt_of_lt_of_le range bound) fits startPos
    (Nat.le_trans le limit) loan'
  let done := subtractPositions p key q le (Nat.lt_of_le_of_lt limit fits)
  exact ⟨q, first.thenDo (arg.thenDo (top.thenDo (next.thenDo (bottom.thenDo done)))),
    almost.trans kq⟩

theorem Readers.columns [UnitEntry] {fmt : Layout} {raw : Bytes} {n : Nat}
    (readers : Readers fmt raw n) (fit : raw.length < Retained.limit) : Columns fmt raw n :=
  ⟨columnFromPositions fit readers.keys, fun base h => columnFromPositions fit (readers.values base h)⟩

end Removals
