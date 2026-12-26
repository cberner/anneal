-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeleteArrays

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open TreeFlow.Cascade (Held)

-- Packing allocates its outputs before the old references are retired.
-- Until those releases, every old address still decodes the same way.
def Retains (d e : Directory) := ∀ p, Held d p → e p = d p

variable {f : Slot} {b : Span} {w : Parent} {p : Page} {t : View}
  {d e db : Directory} {pins : List Page} {h : Nat} {cmp : Compare}
  {xs : List Entry} {z : Joined} {rs ts : List Request} {u : Reply}

theorem Retains.fresh {out : Option Node} (fresh : Fresh d p) :
    Retains d (put d p out) :=
  fun _ ok => away d _ (ok.ne fresh)

theorem Retains.holds (same : Retains d e) (ok : Held d p) : Held e p := by
  let ⟨_, loc⟩ := ok
  exact ⟨_, (same p ok).trans loc⟩

theorem Retains.trans (one : Retains d e) (two : Retains e db) : Retains d db :=
  fun q ok => (two q (one.holds ok)).trans (one q ok)

theorem Retains.keep (same : Retains d e) (reserved : Reserved d pins) :
    Reserved e pins := fun _ m => same.holds (reserved _ m)

theorem Context.reserved (a : Context f w p d e pins h t) (adj : Beside f w b) :
    Reserved e (peer w :: w.parent :: pins) :=
  a.held.cons (adj.number.symm ▸ (a.kept _ adj.member).image.atRoot)

theorem Context.known (a : Context f w p d e pins h t) (adj : Beside f w b) :
    ∀ q, q ∈ replaced w → q ∈ t.pages := by
  intro q m
  cases m with
  | head =>
    rw [adj.number]
    exact a.opened.lift (Slot.other adj.member) (.head _)
  | tail _ rest =>
    rw [List.eq_of_mem_singleton rest, a.root]
    exact .head _

private theorem retained (a : Context f w p d e pins h t) (adj : Beside f w b)
    (ord : KeyOrder w.c cmp) (same : Retains e db) :
    ∀ v, v ∈ b.l ++ b.r → Safe w.c db (peer w :: w.parent :: pins) h v := by
  intro v m
  have peerSafe := a.opened.children _ (Slot.other adj.member)
  have old := a.opened.children _ (Slot.other (adj.rest v m))
  have current := a.kept _ (adj.rest v m)
  refine (current.move (fun q hq => same q (current.image.tracked _ hq))
    current.free).pin ?_
  rw [adj.number]
  intro overlap
  let ⟨_, data⟩ := a.data
  let ⟨x, here, there⟩ := old.image.overlap peerSafe.image data overlap (.head _)
  have member : x ∈ inOrder w f.v.rows b.other.rows := by
    unfold inOrder
    split
    · exact List.mem_append_right _ there
    · exact List.mem_append_left _ there
  have asc := a.opened.asc
  rw [a.opened.rows, adj.rows] at asc
  apply lt_irrefl ord x.1
  cases List.mem_append.mp m with
  | inl m =>
    rw [List.append_assoc] at asc
    exact MapProof.across asc (memberRows m here) (List.mem_append_left _ member)
  | inr m =>
    exact MapProof.across asc (List.mem_append_right _ member) (memberRows m here)

theorem inOrderSub {ys : List Entry} (w : Parent) (zs : List Entry)
    (sub : xs.Sublist ys) :
    (inOrder w xs zs).Sublist (inOrder w ys zs) := by
  unfold inOrder
  split
  · exact sub.append (List.Sublist.refl _)
  · exact (List.Sublist.refl _).append sub

def Packed (c : Config) (e : Directory) (pins : List Page) (h : Nat)
    (xs : List Entry) (z : Joined) (rs : List Request) :=
  Retains e (final e rs) ∧
    Forest c (final e rs) pins h (z.nodes.map Prod.fst) z.keys xs

-- Both forms of sibling absorption rebuild the same parent. Consume
-- the new pages and retire the replaced pair only after finalization.
theorem Context.join (a : Context f w p d e pins h t) (adj : Beside f w b)
    (ord : KeyOrder w.c cmp) (sub : xs.Sublist f.v.rows)
    (built : Packed w.c e (peer w :: w.parent :: pins) h
      (inOrder w xs b.other.rows) z rs)
    (finish : Finalize w.c (final e rs) (w.rebuilt z) u ts) :
    Returned w.c (final e (completed w rs ts)) pins (h + 1) (f.surround xs) u := by
  have part := a.opened.part
  have live := a.opened.live
  rw [adj.views, adj.keys] at part
  rw [adj.views] at live
  have input : Forest w.c (final e rs) (peer w :: w.parent :: pins) h
      (w.rebuilt z).pages (w.rebuilt z).keys (f.surround xs) := by
    rw [adj.pages a.link, adj.separators a.link, adj.rows]
    refine built.2.replace (vs := inOrder w [f.v] [b.other])
      (ks := [w.key w.low]) ord.trans part live adj.before ?_ ?_
      (retained a adj ord built.1)
    · unfold inOrder; split <;> rfl
    · rw [Beside.union]
      exact fun _ m => .inl ((inOrderSub w _ sub).subset m)
  have result := Returned.finish (built.1.keep (a.reserved adj)) input finish
  rw [completed, SpliceRun.finalApp, SpliceRun.finalApp]
  exact (result.unpin (out := none)).unpin

end TreeEdit
