-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetEdgeMath
public import LeafWidths
public import LeafStart

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (payloadWidth asWidth)

theorem keyFits {fmt : Layout} {raw : Bytes} {xs : List Entry} {w : Nat}
    (fit : LeafFits fmt raw xs) (small : raw.length < Retained.limit)
    (eq : fmt.keyWidth = some w) : Search.Fits w := by
  cases xs with
  | nil => exact False.elim (fit.1 rfl)
  | cons x xs =>
    have someWidth := (fit.2.2.1 x (List.Mem.head _)).1
    rw [eq] at someWidth
    change x.1.length = w at someWidth
    have full : payloadBytes (x::xs) < Retained.limit :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) fit.2.2.2) small
    rw [← someWidth]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right x.1.length x.2.length)
      (Nat.le_add_right _ _)) full

theorem Page.widths {s : StateTb} {v : Val} {fmt : Layout} {raw : Bytes} {xs : List Entry}
    (page : Page s v fmt raw xs.length) (fit : LeafFits fmt raw xs)
    (small : raw.length < Retained.limit) : Search.Widths s.mem v fmt := by
  let ⟨aid, off, _, _, _, _, arg, key, value, _⟩ := page.fields
  refine ⟨aid, off, arg, asWidth key, asWidth value, ?_⟩
  intro w eq
  rw [eq] at key
  exact ⟨keyFits fit small eq, payloadWidth key⟩

theorem Page.table {s : StateTb} {v : Val} {fmt : Layout} {raw : Bytes} {n : Nat}
    (page : Page s v fmt raw n) : Search.Table s v raw := by
  let ⟨aid, off, p, len, a, b, arg, _, _, field, ref, id, found, size, data, small⟩ := page.fields
  refine ⟨aid, off, p, len, arg, field, ⟨⟨p, len, rfl, ref.valid, size, ?_⟩, ref.live, ref.check⟩, ?_⟩
  · intro aid' alloc id' found'
    change p.allocId = some aid' at id'
    rw [id] at id'
    cases id'
    rw [found] at found'
    cases found'
    exact data
  · intro aid' alloc id' found'
    rw [id] at id'
    cases id'
    rw [found] at found'
    cases found'
    exact small

/-- Only the end-of-key routine remains to establish the two key
position contracts. The start routine either obtains the base of the
key section or invokes the same end routine at the previous index. -/
theorem keyPositions [UnitEntry] {fmt : Layout} {raw : Bytes} {xs : List Entry}
    (fit : LeafFits fmt raw xs) (small : raw.length < Retained.limit)
    (ends : ∀ {s v}, Page s v fmt raw xs.length → Search.EndCalls s v fmt raw xs.length) :
    Positions true fmt raw xs.length (Retained.keyPositions fmt raw xs.length) := by
  intro last s v t i x k page shared below index measure le
  let b : Search.Key := ⟨selected.entryDefId,k,v,t,i⟩
  let calls : Search.EndpointCalls s v fmt raw xs.length :=
    Search.key_start (ends page) (page.widths fit small) small
  have self : Search.Receiver s v t xs.length := ⟨page.header,shared,below⟩
  have run := calls b last (Preserve.refl s) rfl self index measure le
  cases last <;> exact run

end Removals
