-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FileSpace
import BitmapPoolProof

namespace MVCC.FileSpace
open Buddy BitmapOps BitmapPool

variable {s : Store} {a b : Grid} {p : M1.Page} {xs ys : Pool} {r lo hi : Nat}

theorem children (p : M1.Page) (s : Store) (xs : Pool) :
    Prepare s (parent p :: xs) (p :: buddy p :: xs) := by
  have step : Prepare s (parent p :: xs)
      (left p.region (parent p).index p.order :: right p.region (parent p).index p.order :: xs) :=
    .split
  rcases pair p with h | h
  · rw [← h.1, ← h.2] at step
    exact step
  · rw [← h.1, ← h.2] at step
    exact .trans step (.reorder (.swap _ _ _))

theorem Reserve.prepare (path : Reserve a p b) (listed : Lists a xs) (ok : Available s xs) :
    ∃ tail, Lists b tail ∧ Prepare s xs (p :: tail) := by
  induction path with
  | mark free =>
    obtain ⟨tail, perm, bits⟩ := listed.reserve (us := []) ok free
    exact ⟨tail, bits, .reorder perm⟩
  | @split _ q _ _ ih =>
    obtain ⟨tail, bits, above⟩ := ih
    exact ⟨_, bits.clear (buddy q), .trans above (children _ _ _)⟩

theorem Remove.prepare (path : Remove r lo hi a b) (listed : Lists a xs)
    (ok : Available s xs) : ∃ tail, Contents b tail ∧ Prepare s xs tail := by
  induction path generalizing xs with
  | endAt => exact ⟨_, ⟨listed, distinct (us := []) ok⟩, .reorder (.refl _)⟩
  | more _ first _ ih =>
    obtain ⟨zs, bits, above⟩ := first.prepare listed ok
    have next : Prepare s xs zs := .trans above .shrink
    obtain ⟨tail, found, rest⟩ := ih bits (ok.prepare next)
    exact ⟨tail, found, .trans next rest⟩

theorem Remove.matching (path : Remove r lo hi a b) (listed : Lists a xs)
    (ok : Available s xs) (out : Contents b ys) : Prepare s xs ys := by
  obtain ⟨_, actual, steps⟩ := path.prepare listed ok
  have perm := enumeration actual.2 out.2 (fun q => (actual.1 q).symm.trans (out.1 q))
  exact .trans steps (.reorder perm)

theorem skip (s : Store) (xs ys : Pool) : Prepare s (xs ++ ys) ys := by
  induction xs with
  | nil => exact .reorder (.refl _)
  | cons _ _ ih => exact .trans .shrink ih

theorem Discard.prepare (path : Discard r a b) (listed : Lists a xs) :
    ∃ zs, Lists b zs ∧ Prepare s xs zs := by
  let keep := fun p : M1.Page => decide (p.region ≤ r)
  have split := (List.filter_append_perm keep xs).symm.trans List.perm_append_comm
  refine ⟨xs.filter keep, ?_, .trans (.reorder split) (skip _ _ _)⟩
  intro p
  rw [path p, listed p, List.mem_filter]
  exact and_congr Iff.rfl decide_eq_true_iff.symm

theorem Cut.matching {d : Reclaim.Disk} (cut : Cut d a b r lo) (listed : Lists a xs)
    (ok : Available d.arena.store xs) (out : Contents b ys) : Prepare d.arena.store xs ys := by
  obtain ⟨_, _, drop, _, path⟩ := cut.steps
  obtain ⟨_, bits, first⟩ := drop.prepare (s := d.arena.store) listed
  exact .trans first (path.matching bits (ok.prepare first) out)

end MVCC.FileSpace
