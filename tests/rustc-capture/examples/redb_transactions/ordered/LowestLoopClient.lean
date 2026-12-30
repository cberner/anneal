-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LowestLoop

namespace MVCC.LowestLoop.Client
open TypedCalls

theorem switched (law : Law) :
    ∃ t, Bound [.improve, .miss] 1 t ∧
      t.events = enter ++
        (visit initial .improve ++
          (visit (advance initial .improve) .miss ++
            (leave ++ halves (advance initial .improve).index
              (advance initial .improve).block 1))) := by
  obtain ⟨t, ok⟩ := (law [.improve, .miss] 1).1
  exact ⟨t, ok, ((law _ _).2 t ok).1⟩

theorem wrongLoser (t : Call) (ok : Bound [.improve] 1 t) :
    ¬Bound [.retain] 1 t := by
  intro other
  exact (by decide : path [.improve] 1 ≠ path [.retain] 1) (ok.2.symm.trans other.2)

theorem missingSplit (t : Call) (ok : Bound [.improve] 1 t) :
    ¬Bound [.improve] 0 t := by
  intro other
  exact (by decide : path [.improve] 1 ≠ path [.improve] 0) (ok.2.symm.trans other.2)

end MVCC.LowestLoop.Client
