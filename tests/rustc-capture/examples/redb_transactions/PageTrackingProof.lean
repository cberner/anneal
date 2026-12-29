-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageTracking
import BuddyCodeProof

namespace MVCC.PageTracking

theorem paths : Paths :=
  ⟨BuddyCode.tracking, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ignored (ps : List Nat) : Tracks .ignore ps :=
  ⟨.nil, fun _ h => by cases h⟩

theorem law : Law := by
  refine ⟨paths, ?_⟩
  intro t ps valid
  constructor
  · intro result h
    cases t <;> cases h with
    | inl h | inr h =>
      cases h <;> exact ⟨rfl, valid.1, valid.2, rfl⟩
  · intro p data t'
    constructor
    · intro upd fresh
      cases data with
      | false =>
        cases upd
        exact ⟨valid.1, fun _ h => .tail _ (valid.2 _ h)⟩
      | true =>
        cases t with
        | closed => cases upd
        | ignore => cases upd; exact ignored _
        | track xs =>
          have absent : p ∉ xs := fun h => fresh (valid.2 p h)
          have eq : xs.contains p = false := by
            cases ht : xs.contains p with
            | false => rfl
            | true => exact False.elim (absent (List.contains_iff_mem.mp ht))
          dsimp only [update, ite_true] at upd
          rw [eq] at upd
          cases upd
          refine ⟨List.nodup_cons.mpr ⟨absent, valid.1⟩, ?_⟩
          intro q m
          exact List.mem_cons.mpr ((List.mem_cons.mp m).imp_right (valid.2 q))
    · intro upd admin
      cases data with
      | false =>
        cases upd
        refine ⟨valid.1, ?_⟩
        intro q m
        exact List.mem_filter.mpr ⟨valid.2 q m,
          bne_iff_ne.mpr (fun eq => admin rfl (eq ▸ m))⟩
      | true =>
        cases t with
        | closed => cases upd
        | ignore => cases upd; exact ignored _
        | track xs =>
          cases hx : xs.contains p with
          | false => simp only [update, hx, ite_true, BEq.rfl] at upd; cases upd
          | true =>
            dsimp only [update, ite_true] at upd
            rw [hx] at upd
            cases upd
            refine ⟨List.Pairwise.filter _ valid.1, ?_⟩
            intro q m
            let ⟨mem, ne⟩ := List.mem_filter.mp m
            exact List.mem_filter.mpr ⟨valid.2 q mem, ne⟩

-- Poisoned trackers cannot silently authorize a release. The Ignore
-- tracker stays disabled across a reset and returns no pages on close.
theorem disabled (p : Nat) :
    reset .ignore = some ([], .ignore) ∧
    update true true p .closed = none ∧ update true false p .closed = none ∧
    close .ignore = some ([], .closed) ∧ close .closed = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end MVCC.PageTracking
