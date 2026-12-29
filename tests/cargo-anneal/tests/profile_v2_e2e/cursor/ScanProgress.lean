-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanConsume
import ScanOpen

namespace Scan
open Spec

variable {w : World} {h : Nat} {t : View} {source : Option View}
variable {a b : Endpoint Bytes} {xs l r : List Entry} {input : Data}
variable {past mid : List Page} {d : Side} {x y : Focus}

-- The two-cursor case is independent of the requested direction until
-- advance_cursor. In particular a backward step still normalizes front.
private theorem both (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (width : w.cfg.keyWidth = w.cfg.valueWidth) (depth : h ≤ 128)
    (left : AtGap w.cfg w.store h t x l (xs ++ r))
    (right : AtGap w.cfg w.store h t y (l ++ xs) r)
    (pre : Prepared w d input past (opened t.root a b (.active x) (.active y)) mid) :
    Progress w h (some t) a b d past input xs := by
  let ⟨z, path, test⟩ := remaining ord route width depth left right a b mid
  cases test with
  | inr fail =>
    let ⟨_, _, s, denied, proof⟩ := fail
    exact remaining_error (s := s) pre denied proof
  | inl ok =>
    let ⟨now, proof⟩ := ok
    cases xs with
    | nil => exact met (p := t.root) (x := z) (y := y) pre proof
    | cons e xs =>
      have checked : Checked w d input past (opened t.root a b (.active z) (.active y)) now :=
        ⟨pre.healthy, _, mid, pre, proof⟩
      cases d with
      | front =>
        exact consume_front (other := .active y) ord route width depth path right checked
          (fun eq => by cases eq)
      | back =>
        exact consume_back (other := .active z) ord route width depth path right checked
          (fun eq => by cases eq)

theorem progress (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (domain : Snapshot w h source)
    (inv : Remaining w h a b source xs input) (d : Side) (past : List Page) :
    Progress w h source a b d past input xs := by
  cases inv with
  | closed lo hi =>
    exact .done rfl (closed_inner w lo hi d past) (exhausted_driver w lo hi d past)
  | @openRange t front back xs window =>
    let ⟨l, r, rows, left, right⟩ := window
    have depth : h ≤ 128 := domain.1
    have tree : WellFormedTree w.cfg w.store h t := domain.2
    have usable := healthy t.root a b front back
    let v := opened t.root a b front back
    cases d with
    | front =>
      rw [List.append_assoc] at rows
      let ⟨x, path, result⟩ :=
        prepare (a := a) (b := b) (own := front) .front ord route width depth tree
          rows left (slot t.root back) past
      cases result with
      | inr fail =>
        let ⟨_, _, s, denied, proof⟩ := fail
        exact prepare_error (s := s) usable denied proof
      | inl ok =>
        let ⟨mid, proof⟩ := ok
        have pre : Prepared w .front v past (opened t.root a b (.active x) back) mid :=
          ⟨usable, proof⟩
        cases back with
        | active y => exact both (y := y) ord route width depth path right pre
        | pending =>
          have checked : Checked w .front v past (opened t.root a b (.active x) .pending) mid :=
            ⟨usable, _, mid, pre, pending_opposite .front t.root a b x mid⟩
          exact consume_front (other := .pending) ord route width depth path right checked
            (fun _ => rfl)
    | back =>
      let ⟨y, path, result⟩ :=
        prepare (a := a) (b := b) (own := back) .back ord route width depth tree
          rows right (slot t.root front) past
      cases result with
      | inr fail =>
        let ⟨_, _, s, denied, proof⟩ := fail
        exact prepare_error (s := s) usable denied proof
      | inl ok =>
        let ⟨mid, proof⟩ := ok
        have pre : Prepared w .back v past (opened t.root a b front (.active y)) mid :=
          ⟨usable, proof⟩
        cases front with
        | active x => exact both (x := x) ord route width depth left path pre
        | pending =>
          have checked : Checked w .back v past (opened t.root a b .pending (.active y)) mid :=
            ⟨usable, _, mid, pre, pending_opposite .back t.root a b y mid⟩
          exact consume_back (other := .pending) ord route width depth left path checked
            (fun _ => rfl)

theorem start_range (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (domain : Snapshot w h source) (a b : Endpoint Bytes) :
    ∃ v, Starts w source a b v ∧ Remaining w h a b source
      (selectedRows w.cmp a b source) v := by
  cases source with
  | none => exact ⟨empty, absent_root a b, .closed .unbounded .unbounded⟩
  | some t =>
    have tree : WellFormedTree w.cfg w.store h t := domain.2
    have openRange := range_bounds (w := w) (log := .live []) t.root a b
    cases eq : inverted w.cmp a b with
    | true =>
      rw [eq] at openRange
      have law := ((MapProof.map_laws w.cfg w.cmp ord).2 w.store h t tree).2.1
      rw [selectedRows, empty_of_inverted ord law eq]
      exact ⟨empty, openRange, .closed .unbounded .unbounded⟩
    | false =>
      rw [eq] at openRange
      exact ⟨_, openRange, .openRange (initial ord route tree eq)⟩

end Scan
