-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PoolFrames

namespace MVCC.PoolFrames.Client
open MemoryOps (State)

theorem grew {x : State} {a : Issue} {p data} (run : Reserve x data p a) :
    ¬Reserve x data p { a with grow := !a.grow } := by
  intro other
  have eq : path a.grow = path (!a.grow) := run.helper.2.symm.trans other.helper.2
  cases grow : a.grow <;> rw [grow] at eq <;> cases eq

theorem disabled (law : Law) (x : State) (p : Nat) (off : x.user = .ignore) :
    ∃ a, Reserve x true p a ∧ a.method = .lowest ∧ a.grow = false ∧
      (Shards.has x.privateSet p = false →
        ReaderFrames.Completed a.record (ShardFrames.record p)
          x.privateSet (Shards.insert x.privateSet p)) := by
  have ok : PageTracking.update true true p x.user = some .ignore := by rw [off]; rfl
  obtain ⟨a, bound, tag, retry, _⟩ := (law x true p).2.2.1 _ .lowest false ok
  exact ⟨a, bound, tag, retry, ((law x true p).1 a bound).recorded⟩

end MVCC.PoolFrames.Client
