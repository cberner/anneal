-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiPopSpec
import ScanLaws
import UpdateDeletePath

namespace TableApi.Pop
open Spec Dispatch Point

variable {f : Bool} {c : Config} {cmp : Compare} {s : Store} {h : Nat}
  {d : PageLog.Directory} {t : View} {e : Entry} {last : Bool} {x : Scan.Focus}

-- The access policy changes the history and may stop descent. It never
-- changes which child or slot the comparator would select.
private theorem policy {w : Scan.World} {g p} (down : Scan.Down w g p x) (allow) :
    Scan.Down { w with allow := allow } g p x := by
  induction down with
  | tip stored fields slot =>
    refine .tip stored fields ?_
    cases slot with
    | first => exact .first
    | last => exact .last
    | before a b => exact .before a b
    | after a b k => exact .after a b k
  | step stored fields slot atChild bytes _ ih =>
    refine .step stored fields ?_ atChild bytes ih
    cases slot with
    | first => exact .first
    | last => exact .last
    | before a b => exact .before a b
    | after a b => exact .after a b

theorem side (types : Types f c) (order : KeyOrder c cmp)
    (base : TreeEdit.Starts c d s h t) (last : Bool) :
    ∃ x e kept, Located f c cmp s last h t x e kept := by
  let w : Scan.World := ⟨c, s, cmp, Scan.probes f c cmp, fun _ _ => true⟩
  have width := types.1.trans types.2.symm
  have route : Scan.Routing w.cfg w.cmp w.search := (Scan.family f order width).2.1
  have cut : Scan.Cut cmp (edge last) (if last then t.rows else [])
      (if last then [] else t.rows) := by
    cases last
    · exact Scan.cut_start _ _
    · exact Scan.cut_past _ _
  have rows : t.rows = (if last then t.rows else []) ++ (if last then [] else t.rows) := by
    cases last
    · rfl
    · exact (List.append_nil t.rows).symm
  obtain ⟨x, atGap, down⟩ := Scan.seek_cut (w := w) order route base.2.1 rows cut
  have shallow := Point.height base.2.1 (Nat.lt_trans base.short (by decide))
  have depth := atGap.depth (w := w) (Nat.le_of_lt shallow)
  have room : ([] : List Scan.Frame).length + x.path.length ≤ 128 := by
    rw [List.length_nil, Nat.zero_add]; exact depth
  have access : ∀ allow,
      let a := { w with allow := allow }
      Scan.Down a (edge last) t.root x ∧ Descended a last t.root x := by
    intro allow
    have go := policy down allow
    exact ⟨go, Scan.descend width go [] [t.root] room⟩
  cases last with
  | false =>
    have has : x.tip.pos < x.tip.len := by
      rw [down.extreme.1 rfl]; exact atGap.bounds.2.1
    obtain ⟨e, tail, split, slot, _⟩ := atGap.next has
    exact ⟨x, e, tail, split, has, slot, atGap, access⟩
  | true =>
    have has : 0 < x.tip.pos := by
      rw [down.extreme.2 rfl]; exact atGap.bounds.2.1
    obtain ⟨e, pre, split, slot, _⟩ := atGap.prev has
    exact ⟨x, e, pre, split, has, slot, atGap, access⟩

-- Decode the same slot in the directory used for deletion. The image
-- comes from the immutable pre-state, not a proposed result of the edit.
theorem matchSlot {kept pick j w g} (base : TreeEdit.Starts c d s h t)
    (loc : Located f c cmp s last h t x e kept) (grants : Grants c pick d s t last x j w g)
    (opened : j.Open d s) :
    Fields.LeafFields c j.a.page j.xs ∧ j.xs[Index last x.tip.pos]? = some e := by
  have fields := (Update.fields base.1.2.2 opened.whereAt opened.saved).1
  obtain ⟨page, xs, stored, data, _, hit⟩ := loc.slot
  rw [← grants.page, opened.saved] at stored
  cases stored
  have counts : xs.length = j.xs.length := data.header.count.read.symm.trans
    fields.header.count.read
  obtain ⟨bound, row⟩ := List.getElem?_eq_some_iff.mp hit
  have enough := bound
  rw [counts] at enough
  have key := (data.entry bound).1
  have val := (data.entry bound).2
  rw [row, counts] at key val
  have other := fields.entry enough
  exact ⟨fields, List.getElem?_eq_some_iff.mpr ⟨enough,
    Prod.ext (other.1.bytes.symm.trans key.bytes) (other.2.bytes.symm.trans val.bytes)⟩⟩

end TableApi.Pop
