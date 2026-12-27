-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PostCode
import ReturnProof

namespace MVCC.ReturnCode

theorem postLaw : PostLaw := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pin more
    cases pin <;> cases more <;> rfl
  · intro data system
    cases data <;> rfl
  · intro data system
    cases data <;> cases system <;> rfl
  · intro bounded
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · cases bounded <;> rfl
    · cases bounded <;> rfl
    · cases bounded <;> rfl
    · cases bounded <;> rfl
    · intro p ps a
      rw [CommitCode.afterNonempty]
      cases a with
      | registered failed => cases failed <;> cases bounded <;> exact ⟨rfl, rfl⟩
      | _ => cases bounded <;> exact ⟨rfl, rfl⟩

theorem answerLaw : AnswerLaw := by
  refine ⟨?_, ?_⟩
  · intro failed
    cases failed <;> rfl
  · intro repair restore
    have paths := CommitCode.dispatch.2.2 repair restore
    refine ⟨?_, ?_, ?_⟩
    · rw [paths.1]
      cases repair <;> cases restore <;> rfl
    · rw [paths.2.1]
      cases repair <;> cases restore <;> rfl
    · intro mode failed
      rw [paths.2.2 mode failed]
      cases repair <;> cases restore <;> cases mode <;> cases failed <;> rfl

theorem law : Law := ⟨early, directLaw, laterLaw, postLaw, answerLaw⟩

end MVCC.ReturnCode
