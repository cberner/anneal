-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CeilRunClient
import DeviceCallProof
import GrantSizeProof
import CallRecords

namespace MVCC.CeilRun
open DeviceCall GrantSize

theorem passes (n : Nat) (single : Bool) (k : Nat) :
    Passes (query n single k) 8 := by
  cases single <;> exact ⟨rfl, rfl, rfl⟩

theorem law : Law := by
  intro n bound
  have valid : Valid (request n) :=
    DeviceCall.law _ _ _ Links.law.allBuddyMir.link_ceil _ (passes n _ _)
  refine ⟨valid, ?_⟩
  intro M i start
  obtain ⟨result, zeros⟩ := DeviceCall.Client.outcome valid start
  have same : (if exactPower n then n else 2 ^ ceil n) = power n := by
    cases h : exactPower n with
    | false => rfl
    | true => exact beq_iff_eq.mp h
  exact ⟨result, zeros.trans (congrArg some same),
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) bound) (by decide),
    Nat.lt_of_le_of_lt bound (by decide)⟩

end MVCC.CeilRun
