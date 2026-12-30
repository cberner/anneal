-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UndoImage

namespace MVCC.UndoImage.Client

-- Change each of the three alternatives while keeping the machine
-- return fixed. A fresh log for the other result cannot rescue it.
theorem resizeFailed (law : Law) (old ps) :
    ∃ i : Calls TagImage.Memory,
      (∃ s, Applied i old ⟨false, 44, 40, true⟩ ps s) ∧
      ¬Started i old ⟨false, 44, 40, false⟩ ∧
      ¬Started i old ⟨false, 44, 44, true⟩ ∧
      ¬Started i old ⟨true, 44, 40, true⟩ := by
  obtain ⟨i, start⟩ := law.1 old ⟨false, 44, 40, true⟩
  obtain ⟨results, fixed⟩ := law.2 _ _ _ _ start
  refine ⟨i, (results ps).1, ?_, ?_, ?_⟩
  · intro ok
    have h : some false = some true := (fixed _ ok).2
    cases h
  · intro ok
    have h : none = some true := (fixed _ ok).2
    cases h
  · intro ok
    cases (fixed _ ok).1

theorem skipped (law : Law) (old ps) :
    ∃ (i : Calls TagImage.Memory) (s : UndoCalls.Stack),
      Applied i old ⟨true, 44, 40, false⟩ ps s ∧ i.growth = none ∧ s.drain = none := by
  obtain ⟨i, start⟩ := law.1 old ⟨true, 44, 40, false⟩
  obtain ⟨s, outcome⟩ := ((law.2 _ _ _ _ start).1 ps).1
  refine ⟨i, s, outcome, ?_, ?_⟩
  · have h := start.drain
    cases eq : i.growth with
    | none => rfl
    | some a => rw [eq] at h; cases h.1
  · have h := outcome.bound.drain
    cases eq : s.drain with
    | none => rfl
    | some a => rw [eq] at h; cases h

end MVCC.UndoImage.Client
