-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafState
import FieldsSpec
import Init.Data.List.Lemmas

namespace LeafEnds
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafContext LeafCall
open WriterEntry (byte slice)
open SharedEntry (seed)

-- These facts follow from the initialized prefix. A variable width
-- requires four actual bytes, and a fixed width requires room for the
-- product used in computing its end.
structure Endpoint (d : Data) (a : Column) (i : Nat) : Prop where
  index : i < d.count
  base : a.base ≤ d.page.length
  bound : a.endAt d.page i ≤ d.page.length
  variableBytes : a.width = none →
    Fields.WordAt d.page (a.slot i) 4 (a.endAt d.page i)

variable {d : Data} {a : Column} {i : Nat} {xs : List Bytes}

theorem endpoint (index : i < d.count) (written : i < xs.length)
    (h : Indexed a d.count d.page xs) : Endpoint d a i := by
  have found : xs[i]? = some xs[i] := List.getElem?_eq_getElem written
  let ⟨room, stop, _, atSlot⟩ := h.item i _ found
  have base : a.base ≤ d.page.length :=
    Nat.le_trans (Nat.le_add_right _ _) h.budget
  refine ⟨index, base, ?_, ?_⟩
  · rw [stop]
    exact Nat.le_trans room.2.1 h.budget
  · intro width
    rw [stop]
    have narrow := room.2.2
    rw [width] at narrow
    exact ⟨Nat.le_trans narrow.1 (Nat.le_trans narrow.2.1 base),
      narrow.2.2, (atSlot width).1, (atSlot width).2⟩

theorem key {old : Bytes} {done : List Entry}
    (h : Prefix d.layout old done d.state) (ready : i < d.index)
    (bound : d.index ≤ d.count) : Endpoint d d.layout.keys i :=
  endpoint (Nat.lt_of_lt_of_le ready bound)
    (by rw [List.length_map, ← h.count]; exact ready) h.keys

theorem value {old : Bytes} {done : List Entry}
    (h : Prefix d.layout old done d.state) (ready : i < d.index)
    (bound : d.index ≤ d.count) : Endpoint d d.layout.values i :=
  endpoint (Nat.lt_of_lt_of_le ready bound)
    (by rw [List.length_map, ← h.count]; exact ready) h.values

end LeafEnds
