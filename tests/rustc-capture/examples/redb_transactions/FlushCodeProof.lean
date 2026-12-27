-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlushCode
import StageCodeProof

namespace MVCC.FlushCode

theorem linked (current : Root) (staged : Option Root) :
    reopened current staged = some (staged.getD current) := by
  cases staged <;> rfl

theorem law : Law := by
  refine ⟨StageCode.law, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, linked⟩
  intro multi
  constructor
  · cases multi <;> exact ⟨rfl, rfl, rfl⟩
  · intro dirty
    cases multi <;> cases dirty <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩

end MVCC.FlushCode
