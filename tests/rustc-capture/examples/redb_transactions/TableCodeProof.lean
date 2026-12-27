-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableCode

namespace MVCC.TableCode

theorem keys : Keys := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem durable : Durable := ⟨rfl, rfl, rfl, rfl⟩
theorem extract : Extract :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem deferred : Deferred := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem scan : Scan :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem filling (pages : List Nat) : fill pages := by
  induction pages with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨rfl, rfl, ih⟩

theorem complete (pages kept : List Nat) : Complete pages kept := by
  unfold Complete
  split
  · exact ⟨rfl, rfl⟩
  · cases kept with
    | nil => exact ⟨rfl, rfl⟩
    | cons p ps => exact ⟨rfl, rfl, filling (p :: ps)⟩

theorem rewrite : Rewrite := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
  intro pages freed kept
  refine ⟨?_, complete _ _⟩
  dsimp only [kept]
  induction pages with
  | nil => rfl
  | cons p ps ih =>
    rw [survivors, ih, List.filter_cons]
    cases freed p <;> rfl

theorem law : Law :=
  ⟨keys, durable, extract, deferred, scan, rewrite⟩

end MVCC.TableCode
