-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicScanClient

namespace MVCC.PublicScan
open Isolation PublicMap TableBytes

theorem next (xs : Rows) (d : Bool) (ds : List Scan.Side) :
    (Scan.normal xs (side false d :: ds)).map reply =
      some (peek (xs.map entry) d) ::
        (Scan.normal (if d then xs.dropLast else xs.tail) ds).map reply := by
  cases d with
  | false => cases xs <;> rfl
  | true =>
    change (Scan.normal xs (.back :: ds)).map reply =
      some (xs.map entry).getLast? :: (Scan.normal xs.dropLast ds).map reply
    rw [Scan.normal, List.getLast?_map, ← List.head?_reverse,
      ← List.reverse_reverse xs.dropLast, ← List.tail_reverse]
    cases xs.reverse <;> rfl

theorem normal (xs : Rows) (rev : Bool) (ds : List Bool) :
    (Scan.normal xs (ds.map (side rev))).map reply =
      (consume (orderedRows xs rev) ds).map some := by
  induction ds generalizing xs with
  | nil => rfl
  | cons d ds ih =>
    have direction : side rev d = side false (if rev then !d else d) := by
      cases rev <;> cases d <;> rfl
    rw [List.map_cons, direction, next, ih, consume, List.map_cons]
    cases rev <;> cases d <;>
      simp only [orderedRows, peek, remove, Bool.not_true, Bool.not_false,
        ite_true, Bool.false_eq_true, ite_false, List.map_tail, List.map_dropLast,
        List.map_reverse, List.head?_reverse, List.getLast?_reverse,
        List.dropLast_reverse, List.tail_reverse]

theorem negative (p : Spec.Entry → Bool) (xs : Rows) (stop : ∀ e ∈ xs, p e = false) :
    xs.takeWhile p = [] ∧ xs.dropWhile p = xs := by
  cases xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons a xs =>
    rw [List.takeWhile_cons, List.dropWhile_cons, stop a (.head _)]
    exact ⟨rfl, rfl⟩

theorem past (xs : Rows) :
    xs.takeWhile (fun e => Spec.earlier Spec.compareBytes e .past) = xs ∧
    xs.dropWhile (fun e => Spec.earlier Spec.compareBytes e .past) = [] := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons a xs ih =>
    rw [List.takeWhile_cons, List.dropWhile_cons, Spec.earlier]
    exact ⟨congrArg (a :: ·) ih.1, ih.2⟩

theorem start (f : File) (seek : Gap.Seek) (xs : Rows) :
    Gap.start (api f) xs seek =
      cursor (Spec.forward Spec.compareBytes .start (position seek) xs)
        (Spec.forward Spec.compareBytes (position seek) .past xs) := by
  have first := negative (fun e => Spec.earlier Spec.compareBytes e .start) xs
    (fun _ _ => rfl)
  rcases seek with ⟨d, b⟩
  cases d <;> cases b <;>
    simp only [position, Gap.start, Gap.bounds, api, scan, range, endpoint, cursor,
      Option.map, Option.getD, Spec.lower, Spec.upper, ite_true, Bool.false_eq_true,
      ite_false, Spec.forward, first.1, first.2, (past xs).2, List.reverse_nil,
      List.map_nil, List.takeWhile_nil]

theorem split (f : File) (seek : Gap.Seek) (l r : Rows)
    (cut : Scan.Cut Spec.compareBytes (position seek) l r) :
    Gap.start (api f) (l ++ r) seek = cursor l r := by
  have first := negative (fun e => Spec.earlier Spec.compareBytes e .start) (l ++ r)
    (fun _ _ => rfl)
  have right := negative _ r cut.2
  rw [start, Spec.forward, Spec.forward, first.2, List.takeWhile_append_of_pos cut.1,
    List.dropWhile_append_of_pos cut.1, right.1, right.2, List.append_nil, (past r).1]

theorem law : Law := ⟨normal, split⟩

end MVCC.PublicScan
