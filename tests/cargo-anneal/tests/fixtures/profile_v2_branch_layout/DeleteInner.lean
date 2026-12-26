-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeleteJoin

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Repair TreeFlow.RemovePath

variable {f : Slot} {b : Span} {w : Parent} {p : Page} {t : View}
  {d e : Directory} {pins : List Page} {h : Nat} {cmp : Compare}
  {xs : List Entry} {z : Joined} {rs ts : List Request} {r u : Reply}
  {ps : List Page} {ks : List Bytes} {page : Bytes}

private theorem pack {c : Config} {part : Parts} (tr : Transitive c)
    (hold : Reserved e pins) (input : Forest c e pins h part.pages part.keys xs)
    (grants : BranchGrants c e part z rs) :
    Packed c e pins (h + 1) xs z rs := by
  cases grants with
  | one _ g space =>
    exact ⟨Retains.fresh space.1.1, (input.allocate hold space.1.1).single⟩
  | two large g j left right =>
    exact ⟨(Retains.fresh left.1.1).trans (Retains.fresh right.1.1),
      input.split (b := part) (g := g) (j := j) tr hold large.1 left.1.1 right.1.1⟩

-- Open the neighboring branch in the original tree. Its root will be
-- released, but every child is still live after the recursive call.
private theorem peerBranch (a : Context f w p d e pins (h + 1) t)
    (adj : Beside f w b) (loc : d (peer w) = some (.branch ps ks)) :
    Forest w.c e (peer w :: w.parent :: pins) h ps ks b.other.rows := by
  have old := a.opened.children _ (Slot.other adj.member)
  rw [adj.number] at loc
  obtain ⟨k, vs, level, roots, part, rows, below, kids⟩ := old.image.ofBranch loc
  cases Nat.succ.inj level
  refine ⟨vs, roots, part, rows.symm, ?_⟩
  intro v m
  have sub := kids v m
  let ⟨_, data⟩ := a.data
  have kept := a.kept _ adj.member
  rw [adj.number]
  refine Safe.pin ⟨sub.frame ?_, ?_, sub.nonempty data⟩ (old.image.noBack sub data)
  · exact fun q mem => a.same _ adj.member q (childPage below m mem)
  · exact fun q mem => kept.free q (childPage below m mem)

private theorem combine {part : Parts} (a : Context f w p d e pins (h + 1) t)
    (adj : Beside f w b) (tr : Transitive w.c) (sub : xs.Sublist f.v.rows)
    (loc : d (peer w) = some (.branch ps ks))
    (pending : Forest w.c e (peer w :: w.parent :: pins) h part.pages part.keys xs) :
    let pair : Pair := ⟨w, page, ps, ks⟩
    Forest w.c e (peer w :: w.parent :: pins) h
      (pair.join part).pages (pair.join part).keys (inOrder w xs b.other.rows) := by
  intro pair
  have other : Forest w.c e (peer w :: w.parent :: pins) h
      pair.data.pages pair.ks b.other.rows := by
    rw [copiedPages]
    exact peerBranch a adj loc
  have bound := adj.bounds a.opened.part sub
  unfold Pair.join inOrder
  by_cases front : w.i < w.neighbor
  · rw [ite_eq_left front] at bound
    rw [ite_eq_left (show pair.p.i < pair.p.neighbor from front), ite_eq_left front]
    unfold Parts.pages
    dsimp only
    rw [List.map_append]
    exact pending.join other tr bound
  · rw [ite_eq_right front] at bound
    rw [ite_eq_right (show ¬pair.p.i < pair.p.neighbor from front), ite_eq_right front]
    unfold Parts.pages
    dsimp only
    rw [List.map_append]
    exact other.join pending tr bound

-- A promoted child is a one-element vector with no keys. The same
-- concatenation and split proof covers it and a pending branch.
theorem Context.inner (a : Context f w p d e pins h t)
    (adj : Beside f w b) (ord : KeyOrder w.c cmp)
    (sub : xs.Sublist f.v.rows) (loc : d (peer w) = some (.branch ps ks))
    (result : Returned w.c e (peer w :: w.parent :: pins) h xs r)
    (act : Inner ⟨w, page, ps, ks⟩ e r u ts) :
    Returned w.c (final e ts) pins (h + 1) (f.surround xs) u := by
  cases act with
  | child x grants finish =>
    obtain ⟨k, rfl, child⟩ := result
    have input := combine (part := Pair.root x) (page := page) a adj ord.trans sub loc
      child.single
    exact a.join adj ord sub (pack ord.trans (a.reserved adj) input grants) finish
  | branch part grants finish =>
    obtain ⟨k, rfl, children⟩ := result
    have input := combine (part := part) (page := page) a adj ord.trans sub loc children
    exact a.join adj ord sub (pack ord.trans (a.reserved adj) input grants) finish

end TreeEdit
