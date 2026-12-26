-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.Contents
public import Anneal.Redb.Decode

@[expose] public section

namespace Anneal.Redb

def Page.repoint (rename : PageNo → PageNo) : Page → Page
  | .leaf xs => .leaf xs
  | .branch ps ks => .branch (ps.map rename) ks

/-- A relocation can change physical addresses, checksums and trailing
padding. The new pages retain their capacities, and every child reference
is rewritten with the same map. Only reachable pages are constrained. -/
def Relocated (fmt : Layout) (before after : Store) (rename : PageNo → PageNo)
    (pages : List PageNo) : Prop :=
  ∀ p, p ∈ pages → ∀ raw node, before p = some raw → decodePage fmt raw = some node →
    ∃ bytes, after (rename p) = some bytes ∧ raw.length ≤ bytes.length ∧
      decodePage fmt bytes = some (node.repoint rename)

private theorem mapped_append (rename : PageNo → PageNo) (xs ys : List PageNo) :
    (xs ++ ys).map rename = xs.map rename ++ ys.map rename := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change rename p :: (ps ++ ys).map rename = rename p :: (ps.map rename ++ ys.map rename)
    rw [ih]

private theorem preimage {rename : PageNo → PageNo} {p : PageNo} {ps : List PageNo}
    (injective : ∀ x y, rename x = rename y → x = y)
    (mem : rename p ∈ ps.map rename) : p ∈ ps := by
  induction ps with
  | nil => cases mem
  | cons q qs ih =>
    change rename p ∈ rename q :: qs.map rename at mem
    have inv : ∀ r, r ∈ rename q :: qs.map rename → r = rename q ∨ r ∈ qs.map rename := by
      intro r h
      cases h with
      | head => exact .inl rfl
      | tail _ m => exact .inr m
    cases inv _ mem with
    | inl h =>
      rw [injective p q h]
      exact .head _
    | inr h => exact .tail q (ih h)

theorem UniquePages.relocate {rename : PageNo → PageNo} {pages : List PageNo}
    (unique : UniquePages pages) (injective : ∀ x y, rename x = rename y → x = y) :
    UniquePages (pages.map rename) := by
  induction unique with
  | nil => exact .nil
  | cons fresh _ ih => exact .cons (fun h => fresh (preimage injective h)) ih

theorem Row.relocate {fmt ord s t rename h roots keys pages entries}
    (row : Row fmt (decodePage fmt) ord s h roots keys pages entries)
    (moved : Relocated fmt s t rename pages) :
    Row fmt (decodePage fmt) ord t h (roots.map rename) keys (pages.map rename) entries := by
  induction row with
  | leaf live read fit sorted =>
    cases moved _ (.head _) _ _ live read with
    | intro bytes result =>
      exact .leaf result.1 result.2.2
        ⟨fit.1, fit.2.1, fit.2.2.1, Nat.le_trans fit.2.2.2 result.2.1⟩ sorted
  | join _ _ partition left right =>
    rw [mapped_append]
    exact .join (left (fun p hp => moved p (List.mem_append_left _ hp)))
      (right (fun p hp => moved p (List.mem_append_right _ hp))) partition
  | branch live read fit _ children =>
    cases moved _ (.head _) _ _ live read with
    | intro bytes result =>
      exact .branch result.1 result.2.2
        ⟨fit.1, fit.2.1, fit.2.2.1, Nat.le_trans fit.2.2.2 result.2.1⟩
        (children (fun p hp => moved p (.tail _ hp)))

/-- Moving a nonempty tree preserves its height, distinct pages and
ordered contents. The empty root requires no store accesses. -/
theorem relocate_tree {fmt ord s t rename h p pages xs}
    (row : Row fmt (decodePage fmt) ord s h [p] [] pages xs)
    (unique : UniquePages pages) (injective : ∀ x y, rename x = rename y → x = y)
    (moved : Relocated fmt s t rename pages) :
    ValidTree fmt ord t (some (rename p)) xs :=
  ⟨h, pages.map rename, unique.relocate injective, row.relocate moved⟩

end Anneal.Redb
