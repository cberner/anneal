-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanInner

namespace Scan
open Spec

variable {w : World} {h : Nat} {t : View} {x : Focus}
variable {a b : Endpoint Bytes} {l xs r : List Entry} {other : End}
variable {input : Data} {past now : List Page}

-- With both ends active, the previous comparison has already ruled out
-- an empty interval. With one end pending, the first row past the bound
-- can be fetched and discarded and must never reach the caller.
theorem consume_front (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (width : w.cfg.keyWidth = w.cfg.valueWidth) (depth : h ≤ 128)
    (left : AtGap w.cfg w.store h t x l (xs ++ r))
    (right : Holds w.cfg w.store w.cmp h t (upper b) (l ++ xs) r other)
    (pre : Checked w .front input past (opened t.root a b (.active x) other) now)
    (lazyEnd : xs = [] → other = .pending) :
    Progress w h (some t) a b .front past input xs := by
  cases next ord route width depth left now with
  | inl stop =>
    let ⟨eq, trace⟩ := stop
    have empty := (List.append_eq_nil_iff.mp eq).1
    subst xs
    cases advance .front a b (slot t.root other) absent trace with
    | inl ok =>
      let ⟨_, proof⟩ := ok
      exact no_guard (p := t.root) (left := active (cursor t.root x))
        (right := slot t.root other) pre proof
    | inr fail =>
      let ⟨_, _, s, denied, proof⟩ := fail
      exact advance_error (s := s) pre denied proof
  | inr found =>
    let ⟨e, tail, y, g, eq, path, backed, trace⟩ := found
    cases advance .front a b (slot t.root other) (present g.data) trace with
    | inr fail =>
      let ⟨_, _, s, denied, proof⟩ := fail
      exact advance_error (s := s) pre denied proof
    | inl ok =>
      let ⟨_, proof⟩ := ok
      cases xs with
      | nil =>
        have lazy := lazyEnd rfl
        subst other
        have cut : Cut w.cmp (upper b) (l ++ []) r := right
        have he : e ∈ r := by
          rw [List.nil_append] at eq
          rw [eq]; exact .head _
        exact outside (p := t.root) (own := active (cursor t.root y)) pre backed proof
          (cut.2 e he)
      | cons row rest =>
        rw [List.cons_append] at eq
        cases eq
        refine yielded (p := t.root) (own := active (cursor t.root y))
          (oppositeSide := other) pre backed proof (.front _ _) ?_ ?_
        · refine Remaining.openRange (front := .active y) (back := other)
            ⟨l ++ [e], r, ?_, path, ?_⟩
          · exact path.rows.trans (List.append_assoc _ _ _).symm
          · rw [List.append_assoc]; exact right
        · cases other with
          | active => exact True.intro
          | pending =>
            have cut : Cut w.cmp (upper b) (l ++ e :: rest) r := right
            exact cut.1 e (List.mem_append_right _ (.head _))

theorem consume_back (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (width : w.cfg.keyWidth = w.cfg.valueWidth) (depth : h ≤ 128)
    (left : Holds w.cfg w.store w.cmp h t (lower a) l (xs ++ r) other)
    (right : AtGap w.cfg w.store h t x (l ++ xs) r)
    (pre : Checked w .back input past (opened t.root a b other (.active x)) now)
    (lazyEnd : xs = [] → other = .pending) :
    Progress w h (some t) a b .back past input xs := by
  cases prev ord route width depth right now with
  | inl stop =>
    let ⟨eq, trace⟩ := stop
    have empty := (List.append_eq_nil_iff.mp eq).2
    subst xs
    cases advance .back a b (slot t.root other) absent trace with
    | inl ok =>
      let ⟨_, proof⟩ := ok
      exact no_guard (p := t.root) (left := slot t.root other)
        (right := active (cursor t.root x)) pre proof
    | inr fail =>
      let ⟨_, _, s, denied, proof⟩ := fail
      exact advance_error (s := s) pre denied proof
  | inr found =>
    let ⟨e, preRows, y, g, eq, path, backed, trace⟩ := found
    cases advance .back a b (slot t.root other) (present g.data) trace with
    | inr fail =>
      let ⟨_, _, s, denied, proof⟩ := fail
      exact advance_error (s := s) pre denied proof
    | inl ok =>
      let ⟨_, proof⟩ := ok
      cases Decidable.em (xs = []) with
      | inl empty =>
        have lazy := lazyEnd empty
        subst other
        subst xs
        have cut : Cut w.cmp (lower a) l ([] ++ r) := left
        have he : e ∈ l := by
          rw [List.append_nil] at eq
          rw [eq]; exact List.mem_append_right _ (.head _)
        refine outside (p := t.root) (own := active (cursor t.root y)) pre backed proof ?_
        rw [inBounds, cut.1 e he]; rfl
      | inr ne =>
        let ⟨rest, row, split⟩ := exists_last ne
        subst xs
        rw [← List.append_assoc] at eq
        have same := List.append_inj_left' eq rfl
        subst preRows
        have last := List.append_cancel_left eq
        cases last
        refine yielded (p := t.root) (own := active (cursor t.root y))
          (oppositeSide := other) pre backed proof (.back _ _) ?_ ?_
        · refine Remaining.openRange (front := other) (back := .active y)
            ⟨l, e :: r, path.rows, ?_, path⟩
          rw [List.append_assoc] at left
          exact left
        · cases other with
          | active => exact True.intro
          | pending =>
            have cut : Cut w.cmp (lower a) l ((rest ++ [e]) ++ r) := left
            have mem : e ∈ (rest ++ [e]) ++ r :=
              List.mem_append_left _ (List.mem_append_right _ (.head _))
            rw [Admitted, inBounds, cut.2 e mem]; rfl

end Scan
