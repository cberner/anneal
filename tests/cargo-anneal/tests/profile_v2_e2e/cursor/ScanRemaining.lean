-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanCompareRun
import ScanInit

namespace Scan
open Spec Trusted.MirSemantics

variable {w : World} {x y z : Focus} {t : View} {h : Nat}
variable {l r xs : List Entry} {past done : List Page} {p : Page}

theorem pending_opposite (d : Side) (p : Page) (a b : Endpoint Bytes)
    (x : Focus) (past : List Page) :
    let v := state d p a b (active (cursor p x)) pending
    Trace w .remaining [.mutable v] (.live past) (.live past) (ok (.bits 1)) [v] := by
  cases d <;> exact .done rfl

private theorem compared {o : OrderingVal}
    (normalized : Trace w .normalize [.mutable (cursor p x)]
      (.live past) (.live done) (ok unit) [cursor p z])
    (comparison : CompareTrace w (.live done) p z y o)
    (a b : Endpoint Bytes) :
    Trace w .remaining [.mutable (opened p a b (.active x) (.active y))]
      (.live past) (.live done) (ok (flag (isLt o))) [opened p a b (.active z) (.active y)] := by
  cases o <;> exact .call normalized rfl (.call comparison rfl (.done rfl))

private theorem normalized {ready : Bool}
    (width : w.cfg.keyWidth = w.cfg.valueWidth) (depth : h ≤ 128)
    (left : AtGap w.cfg w.store h t x l (xs ++ r))
    (right : AtGap w.cfg w.store h t y (l ++ xs) r)
    (how : Settle w .front x z ready)
    (next : AtGap w.cfg w.store h t z l (xs ++ r))
    (normal : Has .front z.tip ∨ xs ++ r = [])
    (a b : Endpoint Bytes) (past : List Page) :
    Response w .remaining (opened t.root a b (.active x) (.active y)) [] past
      (flag (!xs.isEmpty)) (opened t.root a b (.active z) (.active y)) := by
  cases normalize width how (left.depth depth) (next.depth depth) left.bounds.1
      t.root past with
  | inl ok =>
    let ⟨done, proof⟩ := ok
    let ⟨o, cmp, less⟩ := compare_position next right normal (.live done)
    have same : (!xs.isEmpty) = isLt o := by
      rw [List.length_append, Nat.lt_add_right_iff_pos, List.length_pos_iff] at less
      cases xs with
      | nil =>
        cases eq : isLt o with
        | false => rfl
        | true => exact False.elim (less.mp eq rfl)
      | cons e rest => exact (less.mpr (List.cons_ne_nil e rest)).symm
    rw [same]
    exact .inl ⟨done, compared proof cmp a b⟩
  | inr fail =>
    let ⟨done, q, path, no, proof⟩ := fail
    let bad := cursorValue t.root path (present (leafValue x.tip)) true
    exact .inr ⟨done, q,
      ⟨present (.number t.root), bound a, bound b, active bad, active (cursor t.root y)⟩,
      no, .call proof rfl (.done rfl)⟩

-- The result bit is exactly whether the interval is nonempty. This also
-- accounts for the resolver read that normalization may have to perform
-- to discover that the two ends have already met.
theorem remaining (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (width : w.cfg.keyWidth = w.cfg.valueWidth) (depth : h ≤ 128)
    (left : AtGap w.cfg w.store h t x l (xs ++ r))
    (right : AtGap w.cfg w.store h t y (l ++ xs) r)
    (a b : Endpoint Bytes) (past : List Page) :
    ∃ z, AtGap w.cfg w.store h t z l (xs ++ r) ∧
      Response w .remaining (opened t.root a b (.active x) (.active y)) [] past
        (flag (!xs.isEmpty)) (opened t.root a b (.active z) (.active y)) := by
  cases settle ord route left .front with
  | inl stop =>
    exact ⟨x, left, normalized width depth left right stop.2 left (.inr stop.1) a b past⟩
  | inr go =>
    let ⟨z, how, has, path⟩ := go
    exact ⟨z, path, normalized width depth left right how path (.inl has) a b past⟩

end Scan
