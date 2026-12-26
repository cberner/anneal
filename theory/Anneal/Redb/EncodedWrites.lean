-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.EncodeBranch
public import Anneal.Redb.Mutation

@[expose] public section

namespace Anneal.Redb.Encode

open Mutation

/-!
Construct the tree proof from the bytes written by a builder. Successful
writes may include arbitrary tail space. A branch must use the roots of
the subtrees already built. Their count and the canonical form of each
child number follow from those subtrees and the physical store.
-/

structure LeafInput (fmt : Layout) (xs : List Entry) : Prop where
  nonempty : xs ≠ []
  count : xs.length ≤ 65535
  widths : ∀ x, x ∈ xs → widthOk fmt.keyWidth x.1 ∧ widthOk fmt.valueWidth x.2
  limits : LeafLimits fmt xs

theorem LeafInput.fits {fmt xs} (input : LeafInput fmt xs) (flag : UInt8) (tail : Bytes) :
    LeafFits fmt (leaf fmt flag xs ++ tail) xs := by
  refine ⟨input.nonempty, input.count, input.widths, ?_⟩
  rw [List.length_append, leaf_size]
  exact Nat.le_add_right _ _

theorem build_leaf {fmt ord s t u p xs flag tail}
    (alloc : PhysicalAllocation fmt s t p (leafBytes fmt xs.length (payloadBytes xs)))
    (write : Written t u p (leaf fmt flag xs ++ tail))
    (input : LeafInput fmt xs) (sorted : Ascending ord xs) :
    Rebuild fmt ord s u 0 [p] [] [p] xs :=
  .leaf alloc write (read_leaf flag tail input.count input.widths input.limits)
    input.nonempty input.count input.widths sorted

theorem roots {fmt ord s h ps ks pages xs}
    (row : Row fmt (decodePage fmt) ord s h ps ks pages xs) (store : PhysicalStore fmt s) :
    ps.length = ks.length + 1 ∧ ∀ p, p ∈ ps → Canonical p := by
  induction row with
  | leaf live _ _ _ =>
    refine ⟨rfl, ?_⟩
    intro p mem
    cases mem with
    | head =>
      have shape := store.1 _ _ live
      exact ⟨shape.1, shape.2.1⟩
    | tail _ h => cases h
  | join _ _ _ first rest =>
    refine ⟨congrArg Nat.succ rest.1, ?_⟩
    intro p mem
    cases mem with
    | head => exact first.2 _ (.head _)
    | tail _ h => exact rest.2 _ h
  | branch live _ _ _ _ =>
    refine ⟨rfl, ?_⟩
    intro p mem
    cases mem with
    | head =>
      have shape := store.1 _ _ live
      exact ⟨shape.1, shape.2.1⟩
    | tail _ h => cases h

structure BranchInput (fmt : Layout) (ks : List Bytes) : Prop where
  nonempty : ks ≠ []
  count : ks.length ≤ 65535
  widths : ∀ k, k ∈ ks → widthOk fmt.keyWidth k
  limit : Fits fmt.keyWidth (branchBytes fmt ks.length (data ks).length)

theorem build_branch {fmt ord s t u v h p ps ks pages xs flag pad sums tail}
    (children : Rebuild fmt ord s t h ps ks pages xs) (store : PhysicalStore fmt s)
    (alloc : PhysicalAllocation fmt t u p
      (branchBytes fmt ks.length (ks.foldr (fun k n => k.length + n) 0)))
    (write : Written u v p (branch fmt flag pad sums ps ks ++ tail))
    (reserved : pad.length = 4) (checks : sums.length = ps.length)
    (input : BranchInput fmt ks) :
    Rebuild fmt ord s v (h + 1) [p] [] (p :: pages) xs := by
  let ⟨count, canon⟩ := roots children.correct.2.2 (children.physical store)
  exact .branch children alloc write
    (read_branch flag tail reserved checks input.count count canon input.widths input.limit)
    input.nonempty input.count input.widths

/-- The write made when a deletion guard is released completes the logical
removal and restores the length invariant. Ancestor pages are unchanged. -/
theorem finish_deletion {fmt ord s t root n xs p e left right flag tail}
    (pending : PendingRemoval fmt ord s root n xs p e left right)
    (write : Written s t p (leaf fmt flag (left ++ right) ++ tail))
    (input : LeafInput fmt (left ++ right)) :
    ∃ ys, Removed e xs ys ∧ Counted fmt ord t (some root) n ys :=
  pending.complete write (read_leaf flag tail input.count input.widths input.limits)

end Anneal.Redb.Encode
