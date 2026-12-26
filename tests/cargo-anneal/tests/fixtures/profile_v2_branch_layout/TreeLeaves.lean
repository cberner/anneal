-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeBoundary
import InsertTreeSpec

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Cascade TreeFlow.Grow

variable {c : Config} {d : Directory} {pins : List Page} {p q : Page}
  {xs : List Entry} {k : Bytes} {pick : Separator} {g j : Rebuild.Grant}

theorem writeLeaf (hold : Reserved d pins) (fresh : Fresh d p) (ne : xs ≠ []) :
    At c (put d p (some (.leaf xs))) pins 0 p xs :=
  At.leaf (here _ _ _) (hold.fresh fresh) ne

-- Use the builder's byte and count bound to obtain both extrema, then
-- call the separator lemma on exactly the entries adjacent to its cut.
theorem splitLeaf (limits : FillBounds.Runs) (tr : Transitive c)
    (sep : Separates c pick) (hold : Reserved d pins)
    (asc : ordered c xs) (many : 1 < xs.length) (cap : xs.length ≤ 131070)
    (one : Fresh d g.p)
    (two : Fresh (PageLog.advance d (g.make (RemovePath.left xs))) j.p)
    (key : Boundary pick (RemovePath.left xs) (RemovePath.right xs) k) :
    Forest c (final d [g.make (RemovePath.left xs), j.make (RemovePath.right xs)])
      pins 0 [g.p, j.p] [k] xs := by
  let ⟨same, left, right, _⟩ := limits.1 c xs many cap
  have bound := key.between tr sep (same.symm ▸ asc) left.1 right.1
  have result := ((writeLeaf hold one left.1).fresh two).pair
    (writeLeaf (hold.keep one) two right.1) bound
  rw [same] at result
  exact result

def returns (r : Result) := match r.sibling with
  | none => [r.left.1]
  | some (_, x) => [r.left.1, x.1]

def promoted (r : Result) := match r.sibling with
  | none => []
  | some (k, _) => [k]

namespace Edited

variable {a b : Bytes} {r u : Result} {ys : List Entry}

theorem members (edit : Edited a b r xs ys) :
    ∀ y, y ∈ ys → y ∈ xs ∨ y.1 = a := by
  obtain ⟨l, old, right, rfl, rfl, _⟩ := edit
  intro y hy
  cases List.mem_append.mp hy with
  | inl h => exact .inl (List.mem_append_left _ (List.mem_append_left _ h))
  | inr h =>
    cases h with
    | head => exact .inr rfl
    | tail _ m => exact .inl (List.mem_append_right _ m)

theorem size (edit : Edited a b r xs ys) : ys.length = r.length xs.length := by
  obtain ⟨l, old, right, rfl, rfl, changed⟩ := edit
  rw [List.length_append, List.length_cons, Result.length,
    List.length_append, List.length_append]
  cases changed with
  | inl new =>
    rw [new.1, new.2, List.length_nil, Nat.add_zero]
    rfl
  | inr replace =>
    obtain ⟨w, eq⟩ := replace.2
    rw [eq, List.length_singleton, Nat.add_right_comm _ 1]
    cases prev : r.old with
    | none => exact False.elim (replace.1 prev)
    | some => rfl

theorem surround (edit : Edited a b r xs ys) (same : u.old = r.old)
    (pre post : List Entry) :
    Edited a b u (pre ++ xs ++ post) (pre ++ ys ++ post) := by
  obtain ⟨l, old, right, rfl, rfl, changed⟩ := edit
  refine ⟨pre ++ l, old, right ++ post, ?_, ?_, ?_⟩
  · simp only [List.append_assoc]
  · simp only [List.append_assoc, List.cons_append]
  · rw [same]
    exact changed

theorem tip {t : Tip} (hit : t.found = true → t.kv.1 = t.a.k)
    (prev : r.old = t.x.prev) : Edited t.a.k t.a.v r t.old t.rows := by
  cases found : t.found with
  | true =>
    refine ⟨t.l, [t.kv], t.r, ?_, rfl, .inr ⟨?_, t.kv.2, ?_⟩⟩
    · unfold Tip.old Rebuild.source Tip.x
      dsimp only
      rw [found, List.append_assoc]
      rfl
    · rw [prev, LeafCall.Slot.prev, Tip.x]
      dsimp only
      rw [found]
      intro bad
      cases bad
    · rw [← hit found]
  | false =>
    refine ⟨t.l, [], t.r, ?_, rfl, .inl ⟨?_, rfl⟩⟩
    · unfold Tip.old Rebuild.source Tip.x
      dsimp only
      rw [found, List.append_nil]
      rfl
    · rw [prev, LeafCall.Slot.prev, Tip.x]
      dsimp only
      rw [found]
      rfl

end Edited
end TreeEdit
