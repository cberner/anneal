-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedStepsClient
import TypedCallsProof

namespace MVCC.TypedSteps
open MirView TypedCalls

variable {b : Body} {s t u : State} {f : State → State}

theorem Steps.trans (x : Steps b s t) (y : Steps b t u) : Steps b s u := by
  induction x with
  | nil => exact y
  | more _ ih => exact .more (ih y)

theorem count (b s n) : Steps b s (blocks b n s) := by
  induction n generalizing s with
  | zero => exact .nil
  | succ _ ih => exact .more (ih _)

-- A block runner makes progress only on a pending block. Composing
-- with itself preserves both that property and the single-step order.
structure Runner (b : Body) (f : State → State) : Prop where
  walk : ∀ s, Steps b s (f s)
  idle : ∀ s, advance b none s = s → f s = s
  commute : ∀ s, f (advance b none s) = advance b none (f s)
  finish : ∀ s (t : Call), advance b none s = t.exit → f s = t.exit

theorem single (b) : Runner b (advance b none) :=
  ⟨fun _ => .more .nil, fun _ eq => eq, fun _ => rfl, fun _ _ eq => eq⟩

theorem doubled (ok : Runner b f) : Runner b (twice f) := by
  have eq (s) : twice f s = f (f s) := by
    rw [twice]
    cases f s <;> first | rfl | exact (ok.idle _ rfl).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    rw [eq]
    exact (ok.walk s).trans (ok.walk _)
  · intro s fixed
    rw [eq, ok.idle _ fixed, ok.idle _ fixed]
  · intro s
    rw [eq, eq, ok.commute, ok.commute]
  · intro s t done
    rw [eq, ok.finish _ t done, ok.idle t.exit rfl]

theorem eight (ok : Runner b f) : Runner b (twice (twice (twice f))) :=
  doubled (doubled (doubled ok))

theorem chunk (b) : Runner b (run b none) := eight (eight (eight (single b)))

theorem advanceChunk (b n s) :
    native b n (advance b none s) = advance b none (native b n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ _ ih => rw [native, native, (chunk b).commute, ih]

theorem nextChunk (b n s) : native b (n + 1) s = run b none (native b n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (run b none s)

theorem traversed (b n s) : Steps b s (native b n s) := by
  induction n generalizing s with
  | zero => exact .nil
  | succ n ih => exact ((chunk b).walk s).trans (ih _)

theorem finite {last : Call} (steps : Steps b s t) (endAt : t = last.exit) :
    ∃ n, native b n s = last.exit := by
  induction steps with
  | nil => exact ⟨0, endAt⟩
  | @more s t _ ih =>
    obtain ⟨n, ran⟩ := ih endAt
    rw [advanceChunk] at ran
    exact ⟨n + 1, (nextChunk _ _ _).trans ((chunk b).finish _ _ ran)⟩

theorem iffUses (b ds) (t : Call) : Steps b (entry 0 ds) t.exit ↔ Uses b ds t := by
  constructor
  · intro steps
    obtain ⟨n, ran⟩ := finite (last := t) steps rfl
    have got := recovered ran
    exact ⟨⟨n, got.2⟩, got.1⟩
  · intro ok
    obtain ⟨⟨n, ran⟩, eq⟩ := ok
    rw [At, eq] at ran
    rw [← ran]
    exact traversed _ _ _

theorem unique {n m} {x y : Call}
    (left : native b n s = x.exit) (right : native b m s = y.exit) : x = y := by
  have eq : x.exit = y.exit := by
    induction n generalizing m s with
    | zero =>
      change s = _ at left
      rw [left, finalState] at right
      exact right
    | succ n ih =>
      cases m with
      | zero =>
        change s = _ at right
        rw [right, finalState] at left
        exact left.symm
      | succ m => exact ih (s := run b none s) (m := m) left right
  cases x
  cases y
  obtain ⟨rfl, rfl⟩ := State.returned.inj eq
  rfl

theorem law : Law := by
  intro b
  refine ⟨count b, ?_⟩
  intro ds
  refine ⟨iffUses b ds, ?_⟩
  intro t u left right
  obtain ⟨⟨_, x⟩, p⟩ := left
  obtain ⟨⟨_, y⟩, q⟩ := right
  rw [At, p] at x
  rw [At, q] at y
  exact unique x y

end MVCC.TypedSteps
