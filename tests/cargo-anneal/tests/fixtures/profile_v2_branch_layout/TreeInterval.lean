-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeleteLocal

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Repair

-- interval reads n consecutive slots. The default values in number and
-- key are unreachable in a slice of the original vectors.
private theorem intervalRead {α β : Type} {all : List α} {read : Nat → β}
    (get : β → α) (ok : ∀ i a, all[i]? = some a → get (read i) = a)
    (l xs r : List α) (shape : all = l ++ (xs ++ r)) :
    (interval read l.length xs.length).map get = xs := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    have atX : all[l.length]? = some x := by
      rw [shape, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have tail := ih (l ++ [x]) (by rw [shape, List.append_assoc]; rfl)
    rw [List.length_append, List.length_singleton] at tail
    rw [List.length_cons, interval, List.map_cons, ok _ _ atX, tail]

theorem pageInterval (w : Parent) (l ps r : List Page)
    (eq : w.a.ps = l ++ (ps ++ r)) :
    (interval w.node l.length ps.length).map Prod.fst = ps := by
  apply intervalRead _ _ l ps r eq
  intro i a atA
  rw [Parent.node, Parent.number, atA]
  rfl

theorem keyInterval (w : Parent) (l ks r : List Bytes)
    (eq : w.a.ks = l ++ (ks ++ r)) :
    interval w.key l.length ks.length = ks := by
  rw [← projectKeys (interval _ _ _)]
  apply intervalRead _ _ l ks r eq
  intro i a atA
  rw [Parent.key, atA]
  rfl

theorem allPages (w : Parent) :
    (interval w.node 0 w.n).map Prod.fst = w.a.ps :=
  pageInterval w [] w.a.ps [] (List.append_nil _).symm

theorem copiedPages (a : Pair) : a.data.pages = a.ps :=
  allPages ⟨a.peer, 0⟩

theorem exchangedPages (l : Leaves) :
    l.exchanged.pages = l.p.a.ps.set l.p.i l.q := by
  unfold Parts.pages Leaves.exchanged
  dsimp only
  rw [List.map_set, allPages]

end TreeEdit
