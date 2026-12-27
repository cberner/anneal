-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Queries

namespace MVCC.Isolation
variable {M : Type} {a : Api M}

theorem Api.unique {s : Store} {r : Root} {q : Query} {x y : Answer}
    (left : a.traverse s r q x) (right : a.traverse s r q y) : x = y := by
  let ⟨n, l⟩ := left
  let ⟨k, r⟩ := right
  have first := l (max n k + 1) (Nat.lt_succ_of_le (Nat.le_max_left _ _))
  have last := r (max n k + 1) (Nat.lt_succ_of_le (Nat.le_max_right _ _))
  exact Option.some.inj (first.symm.trans last)

theorem Laws.result (ok : Laws a) {s r m} (rep : a.represents s r m) :
    Result a s r m := by
  intro q v
  have seen := ok.observe s _ m rep q
  exact ⟨fun h => ⟨h.1, Api.unique h.2 seen⟩, fun h => ⟨h.1, h.2.symm ▸ seen⟩⟩

theorem Laws.inspect (laws : Laws a) {s : Store} {w : Draft M}
    (tree : a.privateTree s w.version.user.root w.pending w.version.user.data)
    (q : Query) (v : Answer) :
    a.inspect s w q v ↔ a.present s w.version.user.root ∧
      v = a.expected w.version.user.data q := by
  have seen := laws.observe s _ _ tree.2 q
  exact ⟨fun h => ⟨h.1, Api.unique h.2 seen⟩, fun h => ⟨h.1, h.2.symm ▸ seen⟩⟩

theorem Laws.keepPrivate (laws : Laws a) {s t r p m}
    (tree : a.privateTree s r p m) (same : a.privateFrame s t r p) :
    a.privateTree t r p m := by
  cases p with
  | none => exact ⟨(fun h => by cases h), laws.frame _ _ _ _ tree.2 same.1⟩
  | some table =>
    refine ⟨?_, laws.keepTable _ _ _ _ tree.2 (same.2 _ rfl)⟩
    unfold Api.present
    rw [laws.stable _ _ _ same.1]
    exact tree.1

theorem readLaw : ReadLaw := fun _ _ laws _ _ _ => laws.result

end MVCC.Isolation
