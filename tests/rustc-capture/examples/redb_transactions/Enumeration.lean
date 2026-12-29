-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.List.Perm

namespace MVCC

-- Both the bitmap and the sharded ledger expose an unordered set.
-- Match two enumerations by peeling a known member out of the
-- second list. This needs no choice of equality test on page types.
theorem enumeration {α : Type} {xs ys : List α} (hx : xs.Nodup)
    (hy : ys.Nodup) (same : ∀ p, p ∈ xs ↔ p ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons y ys => exact False.elim (List.not_mem_nil ((same y).mpr (.head _)))
  | cons x xs ih =>
    let ⟨l, r, split⟩ := List.mem_iff_append.mp ((same x).mp (.head _))
    have perm : ys.Perm (x :: (l ++ r)) := split ▸ List.perm_middle
    let ⟨nx, ux⟩ := List.nodup_cons.mp hx
    let ⟨ny, uy⟩ := List.nodup_cons.mp (perm.nodup_iff.mp hy)
    refine List.Perm.trans (.cons x (ih ux uy ?_)) perm.symm
    intro p
    have member := (same p).trans perm.mem_iff
    constructor
    · intro h
      exact (List.mem_cons.mp (member.mp (.tail _ h))).resolve_left
        (fun eq => nx (eq ▸ h))
    · intro h
      exact (List.mem_cons.mp (member.mpr (.tail _ h))).resolve_left
        (fun eq => ny (eq ▸ h))

end MVCC
