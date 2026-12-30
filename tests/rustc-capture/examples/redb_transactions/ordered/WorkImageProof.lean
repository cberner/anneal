-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WorkImageClient

namespace MVCC.WorkImage
open Isolation Driver.Loops

theorem marked (m : Durability) (d s : Batch) (stop : Option Nat) :
    (batches m (d.ids ++ s.ids) stop).flatten = NativeSweep.marked d s stop := by
  cases stop with
  | some n => rfl
  | none =>
    unfold NativeSweep.marked
    cases m with
    | immediate => exact List.append_nil _
    | deferred =>
      rw [batches]
      induction (d.ids ++ s.ids) with
      | nil => rfl
      | cons x xs ih => exact congrArg (List.cons x) ih

theorem law : Law := by
  intro m d s stop more
  refine ⟨inputs more, ?_⟩
  intro M is h
  obtain ⟨checked, events⟩ := effect h
  have same := events.trans (marked m d s stop)
  refine ⟨checked, same, ?_, ?_⟩
  · intro A t id extra
    rw [filtered, same]
    cases m <;> rfl
  · intro short
    cases stop with
    | none => exact False.elim (short rfl)
    | some n =>
      cases is
      · rfl
      · cases h

namespace Client

def data : Batch := ⟨[[7], [8]], [3, 5]⟩
def system : Batch := ⟨[[10], [11]], [5, 6]⟩

theorem repeated : remaining [3, 4, 5, 6, 7] (data.ids ++ system.ids) = [4, 7] := rfl

theorem failed (M) (is : List (Call M))
    (h : Entered (batches .deferred (data.ids ++ system.ids) (some 1)) is) :
    is = [] ∧ remaining [3, 4, 5, 6, 7] (removed is) = [3, 4, 5, 6, 7] := by
  have nil := ((law .deferred data system (some 1)).2 M is h).interrupted (by decide)
  rw [nil]
  exact ⟨rfl, rfl⟩

end Client
end MVCC.WorkImage
