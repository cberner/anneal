-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WorkImage
import HorizonDeviceProof

namespace MVCC.WorkImage

theorem inputs (xs : List (List Nat)) : ∃ is : List Sample, Entered xs is := by
  induction xs with
  | nil => exact ⟨[], trivial⟩
  | cons v xs ih =>
    obtain ⟨is, h⟩ := ih
    obtain ⟨i, call⟩ := (HorizonDevice.law.mark v).available
    exact ⟨i :: is, call, h⟩

theorem effect {M xs} {is : List (Call M)} (h : Entered xs is) :
    (∃ ts, Checked xs is ts) ∧ removed is = xs.flatten := by
  induction xs generalizing is with
  | nil =>
    cases is
    · exact ⟨⟨[], trivial⟩, rfl⟩
    · cases h
  | cons v xs ih =>
    cases is with
    | nil => cases h
    | cons i is =>
      have valid := HorizonDevice.law.mark v
      obtain ⟨t, used⟩ := valid.records
      have ok := valid.bound M i h.1 t used
      obtain ⟨⟨ts, checked⟩, eq⟩ := ih h.2
      refine ⟨⟨t :: ts, ok, checked⟩, ?_⟩
      change (i.view.read i.input.after).log.removed.reverse ++ removed is = _
      rw [eq, ok.result.1, List.reverse_reverse]
      rfl

theorem filtered (ids xs : List Nat) :
    remaining xs ids = xs.filter (fun n => !(ids.contains n)) := by
  induction ids generalizing xs with
  | nil =>
    rw [remaining]
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons x) ih
  | cons i ids ih =>
    rw [remaining, ih, List.filter_filter]
    apply List.filter_congr
    intro n _
    rw [List.contains_cons]
    cases n == i <;> cases ids.contains n <;> rfl

end MVCC.WorkImage
