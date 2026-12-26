-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsGuards
public import InsGrowth
public import InsBoundary

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


/-- Bytes and caller limits at the branch, independently of live locals. -/
structure Facts (d : Input) (raw : Bytes) (rows : List Anneal.Redb.Entry) : Prop where
  ok : WidthsOk d.fmt
  fit : LeafFits d.fmt raw rows
  page : decodePage d.fmt raw = some (.leaf rows)
  bound : raw.length < Nat.pow 2 63
  position : d.pos ≤ rows.length
  pair : d.keyLen.toNat + d.valLen.toNat ≤ 4026531840

namespace Facts
variable {d : Input} {raw : Bytes} {rows : List Anneal.Redb.Entry}

theorem size (h : Facts d raw rows) : Fits raw.length :=
  Nat.lt_trans h.bound (by decide)

theorem count (h : Facts d raw rows) : Fits rows.length :=
  Nat.lt_of_le_of_lt h.fit.2.1 (by decide)

theorem pos (h : Facts d raw rows) : Fits d.pos :=
  Nat.lt_of_le_of_lt h.position h.count

theorem width (h : Facts d raw rows) : ∀ w, d.fmt.keyWidth = some w → Fits w := by
  intro w hw
  cases rows with
  | nil => exact False.elim (h.fit.1 rfl)
  | cons e es =>
    have eq := (h.fit.2.2.1 e (.head _)).1
    rw [hw] at eq
    change e.1.length = w at eq
    rw [← eq]
    have key : e.1.length ≤ payloadBytes (e::es) :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have used : payloadBytes (e::es) ≤ Space.occupied d.fmt (e::es) := Nat.le_add_left _ _
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans key used) h.fit.2.2.2) h.size

theorem sum (h : Facts d raw rows) : Fits (Space.occupied d.fmt rows + d.total) :=
  Space.sum_safe (Nat.lt_of_le_of_lt h.fit.2.2.2 h.bound) h.pair

theorem extra (h : Facts d raw rows) : Fits d.total :=
  Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h.sum

theorem payload (h : Facts d raw rows) : Fits (d.keyLen.toNat + d.valLen.toNat) :=
  Nat.lt_of_le_of_lt h.pair (by decide)

theorem free (h : Facts d raw rows) : Fits (raw.length - Space.occupied d.fmt rows) :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) h.size

end Facts
end Insert
