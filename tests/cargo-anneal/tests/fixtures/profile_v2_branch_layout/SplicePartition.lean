-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceWindow

namespace TreeEdit.Flush
open Spec PageLog TreeFlow SpliceRun Splice

variable {c : Config} {d e : Directory} {cmp : Compare} {f : Slot} {t v : View}
  {h : Nat} {pins : List Page} {l r vs : List View} {lo hi js : List Bytes}
  {xs : List Arm} {rows earlier later : List Entry} {tag : Option Bytes}

-- The slot may have grown into many children. Preserve every other
-- separator and use the chosen bound at the join with the right
-- siblings. This also covers a single child with no stored separator.
theorem rejoin (ord : KeyOrder c cmp)
    (part : Partition c (l ++ v :: r) (lo ++ hi)) (size : l.length = lo.length)
    (new : Partition c vs js) (live : Spec.live vs)
    (low : l ≠ [] → ∀ k, (∀ x, x ∈ v.rows → c.lt k x.1) →
      ∀ x, x ∈ contents vs → c.lt k x.1)
    (high : ∀ y, y ∈ contents r → (∀ x, x ∈ v.rows → c.lt x.1 y.1) →
      ∀ x, x ∈ contents vs → c.lt x.1 y.1)
    (edge : Edge c v.rows (contents vs) hi tag) :
    Partition c (l ++ (vs ++ r)) (lo ++ (js ++ patched tag hi)) := by
  induction l generalizing lo with
  | nil =>
    cases lo with
    | cons => cases size
    | nil =>
      rw [List.nil_append, List.nil_append] at part ⊢
      cases hi with
      | nil =>
        cases part with
        | last =>
          rw [List.append_nil, patched, List.append_nil]
          exact new
      | cons k ks =>
        let ⟨below, above, tail⟩ := pop part
        let ⟨left, choice⟩ := edge k rfl below
        refine Tree.join_children ord.trans new tail live ⟨left, ?_⟩
        intro y m
        cases choice with
        | inl none => rw [none]; exact above y m
        | inr key =>
          let ⟨x, mem, eq⟩ := key
          rw [← eq]
          exact high y m (fun _ found =>
            across ord (below _ found) (above y m)) x mem
  | cons u l ih =>
    cases lo with
    | nil => cases size
    | cons k lo =>
      rw [List.cons_append, List.cons_append] at part ⊢
      let ⟨below, above, tail⟩ := pop part
      have after := low (List.cons_ne_nil _ _)
      refine .next below ?_ (ih tail (Nat.succ.inj size) (fun _ => after))
      intro y m
      rw [Tree.contents_append, Tree.contents_append] at m
      rw [Tree.contents_append, Tree.contents_cons] at above
      cases List.mem_append.mp m with
      | inl left => exact above y (List.mem_append_left _ left)
      | inr suffix =>
        cases List.mem_append.mp suffix with
        | inl mid =>
          exact after _ (fun _ found =>
            above _ (List.mem_append_right _ (List.mem_append_left _ found)))
            _ mid
        | inr last =>
          exact above y (List.mem_append_right _ (List.mem_append_right _ last))

theorem Group.replace (made : Group c e h xs rows)
    (ord : KeyOrder c cmp) (slot : f.Open c d pins h t)
    (kept : f.Kept c e [] h)
    (w : Window c f.v.rows rows
      (earlier ++ contents f.l) (contents f.r ++ later))
    (edge : Edge c f.v.rows rows f.hi tag) :
    Forest c e [] h (f.l.map View.root ++ xs.map Arm.p ++ f.r.map View.root)
      (f.lo ++ keys xs ++ patched tag f.hi) (f.surround rows) := by
  obtain ⟨vs, links, part, rfl, all⟩ := made
  refine ⟨f.l ++ (vs ++ f.r), ?_, ?_, ?_, ?_⟩
  · rw [List.map_append, List.map_append, links, List.append_assoc]
  · rw [List.append_assoc]
    refine rejoin ord slot.part slot.left part (fun _ m => (all _ m).rows) ?_
      (fun _ m => w.before (List.mem_append_left _ m)) edge
    intro live k low
    have left : Spec.live f.l := fun _ m =>
      slot.live _ (List.mem_append_left _ m)
    exact w.lower ord.trans
      (fun bad => rowsLive left live (List.append_eq_nil_iff.mp bad).2) low
  · rw [Tree.contents_append, Tree.contents_append, Slot.surround,
      List.append_assoc]
  · intro u m
    cases List.mem_append.mp m with
    | inl left => exact kept u (List.mem_append_left _ left)
    | inr rest =>
      cases List.mem_append.mp rest with
      | inl mid => exact all u mid
      | inr last => exact kept u (List.mem_append_right _ last)

end TreeEdit.Flush
