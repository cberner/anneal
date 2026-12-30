-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimExtent

namespace MVCC.TrimCut
open TrimPolicy FileSpace Reclaim
open ServiceOps (State)

theorem law : Law := by
  intro d s l ready
  refine ⟨ready.input, ?_⟩
  intro force a xs k nz resize
  let h := smaller l k
  have choice : Result d s.alloc l k := (TrimPolicy.law d s.alloc l ready.input).2 force
  obtain ⟨_, _, valid, free⟩ :=
    TrimWithdraw.law _ _ _ _ _ _ _ _ resize.walk ready.bits ready.available resize.bits
  have rest : Remains s (s.resized a xs) h := by
    intro r i
    refine (free r i).trans ?_
    exact ⟨fun e => ⟨e.1, (retained ready choice e.1).mpr e.2⟩,
      fun e => ⟨e.1, (retained ready choice e.1).mp e.2⟩⟩
  have dims : levels h := by
    unfold h smaller
    split <;> exact ready.orders
  have keep := choice.kept
  exact ⟨⟨choice.valid, dims, keep, extent ready rest, resize.bits.1, valid⟩,
    choice.strict nz, prefixOf (choice.strict nz), rest,
    ⟨⟨_, _, _, resize.walk⟩, resize.bits,
      ⟨h.last, h.width, fun n live => (keep n live).2, rest⟩⟩⟩

end MVCC.TrimCut
