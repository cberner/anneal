-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiGroupSpec
import MultiWalk
import MultiOpen

namespace TableProgress.Multi
open Spec Dispatch Point TableApi

private theorem linked : Linked := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨_, rfl, Scan.Mir.groupWords49, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, Scan.Mir.groupWords0, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      ⟨Scan.Mir.memberWords49, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨Scan.Mir.memberWords0, rfl, rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨_, rfl, Scan.Mir.groupSlices49, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, Scan.Mir.groupSlices0, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      ⟨Scan.Mir.memberSlices49, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨Scan.Mir.memberSlices0, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem visit {f} (g bs ds) (group : Group f) : Visit g bs ds group := by
  cases group with
  | leaf key n fits => exact inlineLaw _ _ _ _ _ (Nat.zero_le _) fits ds
  | branch i _ _ _ fits => exact valuesLaw _ i _ ds fits

private theorem row {f} (d e g bs ds) (group : Group f) :
    groupRow d e g bs ds group := by
  refine ⟨opening.builds _ _ _ _ _, ?_, visit g bs ds group, ?_⟩
  · cases d <;> exact ⟨rfl, rfl⟩
  · intro err; cases d <;> exact ⟨rfl, rfl⟩

theorem totalGroups {f} (decode : Point.Guard → Bytes → Group f) (plan) :
    Total (groups decode plan) := by
  refine ⟨fun _ => trivial, ?_, fun n d e g bs => row _ _ _ _ _ _, ?_⟩
  · intro d; cases d <;> exact ⟨rfl, rfl⟩
  · intro n d err; cases d <;> exact ⟨rfl, rfl⟩

theorem law : Law :=
  ⟨linked, opening, inlineLaw, valuesLaw,
    fun _ i _ _ lo hi decode plan ds => walk i (totalGroups decode plan) lo hi ds, freeLaw⟩

end TableProgress.Multi
