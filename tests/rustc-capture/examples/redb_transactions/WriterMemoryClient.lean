-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterMemory

namespace MVCC.WriterMemory
open Flow

variable {M : Type}

-- No observation between the header copy and flag update. Releasing
-- the state mutex before resetting pending is a protocol violation.
theorem partialInstall (h : Header M) (v : Version M) :
    let s := State.mk ⟨h, h⟩ h .copied []
    observe s false = none ∧ step v s (drop 122 (.result 114)) = none :=
  ⟨rfl, rfl⟩

theorem skippedFlag (h : Header M) (v : Version M) :
    let s := State.mk ⟨h, h⟩ h .staged []
    step v s (.drop (.result 16)) = none := rfl

theorem durableOnly (law : Law) (h : Header M) (v w : Version M) (cfg : Outcome.Policy) :
    (primary h v cfg false).bind (fun s => secondary s.header w true) =
      some ⟨publish h v .immediate, [], true⟩ := by
  rw [((law M h v).2.2.2 cfg false).2, Option.bind_some]
  exact (law M (publish h v .immediate) w).2.1

end MVCC.WriterMemory
