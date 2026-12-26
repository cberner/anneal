-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanFrame
public import RetCallbacks
public import Anneal.Generic.MemFrameExt

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirSymExec.V2.ProgramExec

/-- A mapper that returns after discarding its private stack slot
preserves structural validity for the following service query. -/
theorem MapperSlot.valid {m u : MemoryState}
    (slot : MapperSlot m u) (valid : validCallerMemory ⟨m.allocations⟩ = true)
    (fresh : Fresh m) (pos : 0 < m.nextAllocId) :
    validCallerMemory ⟨u.allocations⟩ = true := by
  cases slot with
  | inl same => rw [same]; exact valid
  | inr more =>
    let ⟨bs, size, eq⟩ := more
    rw [eq]
    refine Anneal.Generic.allocIdsValid_append_singleton [] m.allocations
      (stackAlloc m ⟨8,3⟩ bs false) valid (Nat.ne_of_gt pos) rfl ?_ ?_ ?_
    · intro a ha
      exact Nat.ne_of_gt (fresh a ha)
    · change bs.length < isizeMaxBytes
      rw [size]
      decide +kernel
    · change 3 ≤ 29
      decide +kernel

end Removals
