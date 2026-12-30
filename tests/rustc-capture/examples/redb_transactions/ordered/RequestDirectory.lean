-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageRoutes
import PageBase

namespace MVCC.PageRoutes
open Spec PageLog

variable {c : Config} {s : Spec.Store} {d : Directory} {p : Page} {op : Op}
  {rs : List Request} {out : Option Spec.Bytes}

-- Only the ordinary calls can reserve pages. A deferred erase
-- consumes the already occupied page read by its value guard.
def Grants (d : Directory) : List Request → Prop
  | [] => True
  | r :: tail =>
    (kind r.target r.op = .allocate → Fresh d r.target) ∧ Grants (advance d r) tail

theorem reserves (h : Ready c d p op) (new : kind p op = .allocate) : Fresh d p := by
  cases op with
  | buildLeaf | buildBranch | copyBranch => exact h.1
  | patch =>
    rcases h.1 with fresh | rfl
    · exact fresh
    · simp [kind] at new
  | _ => cases new

theorem grants {k old due pending} (main : Prepared c d rs)
    (guard : Update.Table.Deferred k old due pending) : Grants d (rs ++ pending) := by
  induction rs generalizing d with
  | nil =>
    cases due
    · change pending = [] at guard
      subst pending
      exact trivial
    · obtain ⟨_, _, _, _, rfl⟩ := guard
      exact ⟨(fun bad => by cases bad), trivial⟩
  | cons r rs ih => exact ⟨reserves main.1, ih main.2⟩

def Tracks (s : Spec.Store) (d : Directory) :=
  ∀ p, Direct.mark (s p) = Direct.mark (d p)

theorem absent (track : Tracks s d) (free : Fresh d p) : s p = none := by
  have h := track p
  cases existsAt : d p with
  | none =>
    rw [existsAt] at h
    cases held : s p
    · rfl
    · rw [held] at h
      cases h
  | some node => exact False.elim (different free existsAt rfl)

theorem written (image : effect c s p op = some out) :
    Direct.mark out = Direct.mark (expected op) ∧
    (out = none ↔ kind p op = .retire) := by
  cases op <;> simp only [effect, Option.map_eq_some_iff, Option.some.injEq] at image
  all_goals first | subst out | obtain ⟨_, _, rfl⟩ := image
  all_goals simp [Direct.mark, expected, kind] <;> split <;> simp

theorem updated (track : Tracks s d) (image : effect c s p op = some out) :
    Tracks (put s p out) (advance d ⟨p, op⟩) := by
  intro q
  change Direct.mark (put s p out q) = Direct.mark (put d p (expected op) q)
  unfold put
  by_cases same : q.region = p.region ∧ q.index = p.index ∧ q.order = p.order
  · rw [ite_eq_left same, ite_eq_left same]
    exact (written image).1
  · rw [ite_eq_right same, ite_eq_right same]
    exact track q

theorem live (image : effect c s p op = some out) (edit : kind p op = .edit) :
    s p ≠ none := by
  intro empty
  cases op with
  | buildLeaf | buildBranch | copyBranch | retire => cases edit
  | patch src =>
    have same : p = src := by
      simp [kind] at edit
      cases p
      cases src
      simpa [PageScope.key] using edit
    subst src
    simp [effect, empty] at image
  | _ => simp [effect, empty] at image

end MVCC.PageRoutes
