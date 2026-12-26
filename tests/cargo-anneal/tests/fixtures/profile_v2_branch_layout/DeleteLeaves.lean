-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeleteInner

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Repair TreeFlow.RemovePath

variable {f : Slot} {b : Span} {w : Parent} {p : Page} {t : View}
  {d e : Directory} {pins ps : List Page} {h : Nat} {cmp : Compare}
  {xs ys : List Entry} {z : Joined} {rs ts : List Request} {u : Reply}
  {page : Bytes} {j : Job} {pick : Separator}

private theorem packLeaves {c : Config} (limits : FillBounds.Runs) (tr : Transitive c)
    (sep : Separates c pick) (hold : Reserved e pins) (asc : ordered c xs)
    (cap : xs.length ≤ 131070) (ne : xs ≠ [])
    (grants : LeafGrants c e xs z rs) (key : JoinedKeys pick xs z) :
    Packed c e pins 0 xs z rs := by
  cases grants with
  | one _ g space =>
    exact ⟨Retains.fresh space.1.1, (writeLeaf hold space.1.1 ne).single⟩
  | two split g k one two _ _ =>
    exact ⟨(Retains.fresh one.1.1).trans (Retains.fresh two.1.1),
      splitLeaf (g := g) (j := k) limits tr sep hold asc split.1 cap one.1.1 two.1.1 key⟩

private theorem combined (a : Context f w p d e pins 0 t)
    (adj : Beside f w b) (sub : xs.Sublist f.v.rows) (ne : xs ≠ []) :
    let both := inOrder w xs b.other.rows
    ordered w.c both ∧ both.length ≤ 131070 ∧ both ≠ [] := by
  intro both
  have prior := a.opened.asc
  rw [a.opened.rows, adj.rows] at prior
  have sorted := List.Pairwise.sublist
    (List.sublist_append_left _ _) prior
  have order : ordered w.c both :=
    (List.Pairwise.sublist (inOrderSub w b.other.rows sub)
      (List.Pairwise.sublist (List.sublist_append_right _ _) sorted))
  let ⟨_, data⟩ := a.data
  have one := data _ _ a.opened.child.image.2
  have two := data _ _ (a.opened.children _ (Slot.other adj.member)).image.2
  have count : xs.length ≤ 65535 := Nat.le_trans sub.length_le
    (Nat.le_of_lt_succ one.2.1)
  have other : b.other.rows.length ≤ 65535 := Nat.le_of_lt_succ two.2.1
  refine ⟨order, ?_, ?_⟩
  · unfold both inOrder
    split <;> rw [List.length_append]
    · exact Nat.add_le_add count other
    · exact Nat.add_le_add other count
  · unfold both inOrder
    split
    · exact fun bad => ne (List.append_eq_nil_iff.mp bad).1
    · exact fun bad => ne (List.append_eq_nil_iff.mp bad).2

-- If the neighbor is an oversized singleton, only rebuild the
-- survivors. Otherwise pack both leaves, possibly splitting them
-- again and installing a newly computed separator.
theorem Context.near (limits : FillBounds.Runs) (a : Context f w p d e pins h t)
    (adj : Beside f w b) (ord : KeyOrder w.c cmp) (sep : Separates w.c pick)
    (sub : xs.Sublist f.v.rows) (loc : d (peer w) = some (.leaf ys))
    (result : Returned w.c e (peer w :: w.parent :: pins) h xs (.leaf j))
    (act : Repack pick (neighbors w j page) e j.xs ys u ts ps) :
    (∀ q, q ∈ ps → q ∈ t.pages) ∧
    Returned w.c (final e ts) pins (h + 1) (f.surround xs) u := by
  obtain ⟨rfl, rfl, ne⟩ := result
  rw [adj.number] at loc
  have eq := ((a.opened.children _ (Slot.other adj.member)).image.ofLeaf loc).2
  subst ys
  cases act with
  | spare _ buf space finish =>
    have fresh : Fresh e j.a.q := space.1
    have hold := a.held.keep (out := some (.leaf (j.a.survivorsOf j.xs))) fresh
    have kept : f.Kept w.c (put e j.a.q (some (.leaf (j.a.survivorsOf j.xs))))
        (w.parent :: pins) 0 :=
      fun _ m => (a.kept _ m).fresh fresh
    have saved := a.opened.redirect ord.trans kept (writeLeaf a.held fresh ne)
      (fun _ m => .inl (sub.subset m))
    rw [a.link.pages, a.link.index, a.link.keys] at saved
    have exchanged : Forest w.c (put e j.a.q (some (.leaf (j.a.survivorsOf j.xs))))
        (w.parent :: pins) 0 (neighbors w j page).exchanged.pages
        (neighbors w j page).exchanged.keys (f.surround (j.a.survivorsOf j.xs)) := by
      rw [exchangedPages]
      exact saved
    have endPage := Returned.finish hold exchanged finish
    refine ⟨?_, ?_⟩
    · intro q mem
      have id : q = w.parent := List.eq_of_mem_singleton mem
      rw [id, a.root]
      exact .head _
    · rw [final, SpliceRun.finalApp]
      exact endPage.unpin
  | merge _ _ _ _ grants key finish =>
    let ⟨asc, cap, live⟩ := combined a adj sub ne
    exact ⟨a.known adj, a.join adj ord sub
      (packLeaves limits ord.trans sep (a.reserved adj) asc cap live grants key) finish⟩

end TreeEdit
