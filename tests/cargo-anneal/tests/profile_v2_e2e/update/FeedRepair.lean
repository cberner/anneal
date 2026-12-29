-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FeedSibling

namespace Update.Feed
open Spec TreeFlow PageLog TreeEdit TreeFlow.Repair TreeFlow.RemovePath
open Direct.Primitive

variable {c : Config} {cmp : Compare} {d : Directory} {s : Store}
    {h : Nat} {v u : View} {w : Parent}

def Reached (d : Directory) (v : View) (z : Job × Direct.Cuts.Path × Nat) :=
  let up := z.2.1.up z.1
  Inside v up.ids ∧ ∀ j, up.r = .leaf j → d v.root = some (.leaf j.xs)

-- Above a leaf the only extra original page a repair can consume
-- outside the descent is the other page in this adjacent pair.
theorem lifted (root : w.parent = v.root) (other : peer w ∈ v.pages)
    {z} (before : Reached d u z) (inside : Inside v u.pages)
    (e : Direct.Cuts.Read) (n : Nat) :
    Reached d v (z.1, .branch w e z.2.1, n) := by
  constructor
  · intro p mem
    let a := z.2.1.up z.1
    change p ∈ a.ids ++ (e.apply w a.t.p).ids at mem
    cases List.mem_append.mp mem with
    | inl seen => exact inside p (before.1 _ seen)
    | inr seen =>
      have top : w.parent ∈ v.pages := by rw [root]; exact List.Mem.head _
      have both : Inside v (replaced w) := by
        intro r here
        cases here with
        | head => exact other
        | tail _ rest => rw [List.mem_singleton.mp rest]; exact top
      have just : Inside v [w.parent] := by
        intro r here
        rw [List.mem_singleton.mp here]
        exact top
      cases e with
      | redirect | drop | spare => exact just _ seen
      | inner | merge => exact both _ seen
  · intro j
    cases e with
    | redirect => intro bad; cases bad
    | drop last | spare _ _ _ _ last | inner _ _ _ _ _ last | merge _ _ _ _ _ last =>
      cases last <;> intro bad <;> cases bad

-- Restore the builder's check on the old neighboring rows. These
-- facts follow from the original tree even after a child returned
-- with a different set of writable grants.
private theorem joined {f pick e j n p}
    (sibling : Neighbor w.c d h v u w) (image : Image w.c d h u)
    (loc : d u.root = some (.leaf (Job.xs j)))
    (limits : Reach.Limits d v) (inside : Inside v u.pages)
    (run : adjacent f pick d s e w j n p) :
    Direct.Primitive.near f pick d s e w j n p := by
  unfold adjacent at run
  unfold Direct.Primitive.near
  cases read : s (peer w) with
  | none => rw [read, fetch] at run; exact False.elim run
  | some page =>
    rw [read, fetch] at run
    rw [fetch]
    cases peerRows : leafAt d (peer w) with
    | none => rw [peerRows, fetch] at run; exact False.elim run
    | some ys =>
      rw [peerRows, fetch] at run
      rw [fetch]
      cases run with
      | inl large => exact .inl large
      | inr small =>
        have stored := leaf peerRows
        have asc := sibling.ordered ys stored
        rw [(image.ofLeaf loc).2] at asc
        exact .inr ⟨small.1, ⟨(limits _ (inside _ (List.Mem.head _))).1 _ loc,
          (limits _ sibling.present).1 _ stored, asc⟩, small.2⟩

private theorem combined {f e group n p}
    (sibling : Neighbor w.c d h v u w) (limits : Reach.Limits d v)
    (run : combine f d s e w group n p) :
    Direct.Primitive.inner f d s e w group n p := by
  unfold combine at run
  unfold Direct.Primitive.inner
  cases saved : s (peer w) with
  | none => rw [saved, fetch] at run; exact False.elim run
  | some page =>
    rw [saved, fetch] at run
    rw [fetch]
    cases loc : branchAt d (peer w) with
    | none => rw [loc, fetch] at run; exact False.elim run
    | some pair =>
      rw [loc, fetch] at run
      rw [fetch]
      exact ⟨(limits _ sibling.present).2 _ _ (branch loc), run⟩

theorem repairedRows {f pick e q n p} {r : Reply}
    (sibling : Neighbor w.c d h v u w) (image : Image w.c d h u)
    (leaf : ∀ j, r = .leaf j → d u.root = some (.leaf j.xs))
    (limits : Reach.Limits d v) (inside : Inside v u.pages)
    (run : again f pick d s e w q n r p) :
    Direct.Primitive.repair f pick d s e w q n r p := by
  cases r with
  | leaf j => exact joined sibling image (leaf j rfl) limits inside run
  | child | branch => exact combined sibling limits run
  | tree | empty => exact run

end Update.Feed
