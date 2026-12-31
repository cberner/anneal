-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ParkEndSpec
import Init.RCases

namespace TableProgress.Park
open Spec Point TableApi

theorem endsCorrect (a d v other settled lost) : Ends a d v other settled lost := by
  cases d <;> cases lost <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem bound (p d) : Bound p d := by
  intro ids detached lost rewrite
  cases d with
  | front =>
    cases eq : p.included .front with
    | true =>
      have lt : p.i < p.n := of_decide_eq_true eq
      rw [Focus.access, Focus.bound, eq]
      exact ⟨rfl, .yes 4 rfl lt (.done 5 rfl)⟩
    | false =>
      have hi : ¬p.i < p.n := of_decide_eq_false eq
      rw [Focus.access, Focus.bound, eq]
      exact ⟨rfl, .no 4 rfl hi (.done 5 rfl)⟩
  | back =>
    cases eq : p.included .back with
    | true =>
      have pos : 0 < p.i := of_decide_eq_true eq
      rw [Focus.access, Focus.bound, eq]
      exact ⟨rfl, .yes 4 rfl pos (.no 1 rfl (Nat.not_lt_of_ge pos) (.done 5 rfl))⟩
    | false =>
      have lo : ¬0 < p.i := of_decide_eq_false eq
      rw [Focus.access, Focus.bound, eq]
      exact ⟨rfl, .no 4 rfl lo (.done 5 rfl)⟩

theorem parked (a d other settled lost) : Parked a d other settled lost := by
  refine ⟨?_, fun _ _ => ⟨rfl, ?_⟩⟩
  · intro r
    obtain ⟨flag, payload⟩ := r
    cases d <;> cases flag <;> exact ⟨rfl, .done 4 rfl rfl⟩
  · cases d <;> exact ⟨rfl, .done 20 rfl rfl⟩

theorem saved (a p d ids detached other settled rewrite failure u) :
    Saved a p d ids detached other settled rewrite failure u := by
  cases rewrite with
  | none =>
    cases ids with
    | nil => cases d <;> exact ⟨rfl, .more 8 rfl (.done 10 rfl rfl)⟩
    | cons _ _ => cases d <;> exact ⟨rfl, .more 11 rfl (.done 12 rfl rfl)⟩
  | some _ =>
    cases ids with
    | nil => cases d <;> cases failure <;> exact ⟨rfl, .more 8 rfl (.done 10 rfl rfl)⟩
    | cons _ _ => cases d <;> cases failure <;>
      exact ⟨rfl, .more 11 rfl (.more 4 rfl (.done 9 rfl rfl))⟩

end TableProgress.Park
