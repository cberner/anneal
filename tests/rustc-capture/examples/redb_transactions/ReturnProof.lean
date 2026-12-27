-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnCode
import CommitProof

namespace MVCC.ReturnCode

theorem early : EarlyLaw := by
  intro e r possible
  cases e with
  | repair => cases r <;> cases possible <;> exact ⟨rfl, rfl⟩
  | checksum => cases r <;> exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

theorem directLaw : DirectLaw := by
  refine ⟨rfl, ?_, ?_⟩
  · intro post
    cases post with
    | none => rfl
    | some failed => cases failed <;> rfl
  · intro r
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases r <;> rfl
    · cases r <;> rfl
    · cases r <;> rfl
    · intro post
      cases post with
      | none => cases r <;> rfl
      | some failed => cases failed <;> cases r <;> rfl

theorem laterLaw : LaterLaw := by
  refine ⟨rfl, rfl, ?_⟩
  intro stored result
  cases stored <;> cases result <;> exact ⟨rfl, rfl⟩

end MVCC.ReturnCode
