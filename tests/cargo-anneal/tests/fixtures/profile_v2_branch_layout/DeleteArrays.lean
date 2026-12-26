-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeleteNeighbor

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Repair TreeFlow.RemovePath

namespace Beside
variable {f : Slot} {b : Span} {w : Parent} {p : Page}

theorem union :
    contents (inOrder w [f.v] [b.other]) = inOrder w f.v.rows b.other.rows := by
  unfold inOrder
  split <;> rw [Tree.contents_append, Tree.contents_one, Tree.contents_one]

private theorem beyond (a : Beside f w b) (link : Link f w p) :
    w.beyond = b.r.length := by
  have size : (inOrder w [f.v] [b.other]).length = 2 := by
    unfold inOrder; split <;> rfl
  rw [Parent.beyond, Parent.n, ← link.pages, Slot.pages, List.length_map, a.views,
    List.length_append, List.length_append, size, a.high, ← Nat.add_assoc,
    Nat.add_sub_cancel_left]

theorem pages (a : Beside f w b) (link : Link f w p) (z : Joined) :
    (w.rebuilt z).pages =
      b.l.map View.root ++ z.nodes.map Prod.fst ++ b.r.map View.root := by
  let l := b.l.map View.root
  let both := (inOrder w [f.v] [b.other]).map View.root
  let r := b.r.map View.root
  have ps : w.a.ps = l ++ (both ++ r) := by
    rw [← link.pages, Slot.pages, a.views, List.map_append, List.map_append]
  have count : both.length = 2 := by
    unfold both
    rw [List.length_map]
    unfold inOrder
    split <;> rfl
  have front : w.low = l.length := a.low.trans (List.length_map _).symm
  have start : w.high + 1 = (l ++ both).length := by
    rw [List.length_append, count, a.high, show l.length = _ from List.length_map _]
  have len : w.beyond = r.length := (a.beyond link).trans (List.length_map _).symm
  have first := pageInterval w [] l (both ++ r) ps
  have last := pageInterval w (l ++ both) r []
    (by rw [List.append_nil, List.append_assoc]; exact ps)
  unfold Parts.pages Parent.rebuilt
  dsimp only
  rw [List.map_append, List.map_append, front, start, len,
    show (interval w.node 0 l.length).map Prod.fst = l from first, last]

theorem separators (a : Beside f w b) (link : Link f w p) (z : Joined) :
    (w.rebuilt z).keys = b.lo ++ z.keys ++ b.hi := by
  have ks : w.a.ks = b.lo ++ ([w.key w.low] ++ b.hi) := link.keys.symm.trans a.keys
  have front : w.low = b.lo.length := a.low.trans a.before
  have past : w.high = (b.lo ++ [w.key w.low]).length := by
    rw [List.length_append, a.high, a.before]; rfl
  have first := keyInterval w [] b.lo ([w.key w.low] ++ b.hi) ks
  have last := keyInterval w (b.lo ++ [w.key w.low]) b.hi []
    (by rw [List.append_nil, List.append_assoc]; exact ks)
  have len := (a.beyond link).trans a.after
  unfold Parent.rebuilt
  dsimp only
  rw [show interval w.key 0 w.low = b.lo from front.symm ▸ first,
    past, len, last]

private theorem peel {c : Config} {l vs : List View} {lo ks : List Bytes}
    (part : Partition c (l ++ vs) (lo ++ ks)) (len : l.length = lo.length) :
    Partition c vs ks := by
  induction l generalizing lo with
  | nil =>
    cases lo with
    | nil => exact part
    | cons => cases len
  | cons x l ih =>
    cases lo with
    | nil => cases len
    | cons y lo =>
      rw [List.cons_append, List.cons_append] at part
      exact ih (pop part).2.2 (Nat.succ.inj len)

-- The link key still separates both sets after removing any subset
-- of entries from the selected child.
theorem bounds {c : Config} {xs : List Entry} (a : Beside f w b)
    (part : Partition c f.views f.keys) (sub : xs.Sublist f.v.rows) :
    if w.i < w.neighbor then Between c xs (w.key w.low) b.other.rows
    else Between c b.other.rows (w.key w.low) xs := by
  rw [a.views, a.keys] at part
  have pair := peel part a.before
  unfold inOrder at pair
  split
  · rename_i front
    rw [ite_eq_left front] at pair
    let ⟨left, right, _⟩ := pop pair
    exact ⟨fun y m => left y (sub.subset m),
      fun y m => right y (memberRows (.head _) m)⟩
  · rename_i back
    rw [ite_eq_right back] at pair
    let ⟨left, right, _⟩ := pop pair
    exact ⟨left, fun y m => right y (memberRows (.head _) (sub.subset m))⟩

end Beside
end TreeEdit
