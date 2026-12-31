-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlushCloseSpec
import FlushFrame
import MultiFree

namespace TableProgress.Flush

theorem reset (a) : Reset a := by
  intro pos removed pins poison rewrite buffer
  exact ⟨rfl, .done 5 rfl rfl⟩

theorem closed (low fresh poison failure) : Closed low fresh poison failure := by
  intro tx failed
  cases failure <;> cases poison <;>
    exact ⟨⟨rfl, .done 11 rfl rfl⟩, ⟨rfl, .done 11 rfl rfl⟩, ⟨rfl, .done 3 rfl rfl⟩,
      ⟨rfl, _, rfl, rfl, rfl⟩, ⟨rfl, .done 6 rfl rfl⟩, ⟨rfl, .done 6 rfl rfl⟩⟩

theorem finalize (a u p0 b0 q0 pos buffer poison failure) :
    Finalize a u (state p0 b0 q0) pos buffer poison failure := by
  refine ⟨rfl, rfl, Multi.freeLaw.2 (u.apply a).pool u.root, ?_⟩
  intro pending
  exact ⟨⟨rfl, .done 7 rfl rfl⟩, ⟨rfl, .done 2 rfl rfl⟩, rfl, closed _ _ _ _⟩

theorem quiet (a pos r) : Quiet a pos r :=
  ⟨idle a pos r, finalize .., finalize .., fun _ => finalize ..⟩

end TableProgress.Flush
