-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AllocEntry

namespace MVCC.AllocEntry.Client
open AllocCells

variable {g : Geometry} {n p : Nat} {M : Type} {t : Stack M} {a : PoolFrames.Issue}

theorem inserts (checked : Checked g n p a t) :
    (t.worker.view.read t.worker.input.after).effects =
      [.track p, .helper g n (Slots.bit (GrantFrames.low a.method))] ∧
    (t.entry.view.read t.entry.input.after).effects =
      [.record p, .allocate g n (GrantFrames.low a.method)] :=
  ⟨checked.worker.result.2.1, checked.entry.result.2.1⟩

theorem samePage (checked : Checked g n p a t) {q first len}
    (other : result t.entry = .ok (.writable q first len)) : p = q := by
  have eq := checked.returned.symm.trans other
  cases eq
  rfl

end MVCC.AllocEntry.Client
