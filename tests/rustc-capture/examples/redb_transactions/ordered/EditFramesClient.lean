-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditFrames

namespace MVCC.EditFrames.Client
open Gates

theorem shared (law : Law) {x p} (absent : Shards.contains x.privateSet p = false)
    (site : Site) (fit : Bool) :
    ¬∃ s, Bound x p site fit s := by
  rintro ⟨s, run⟩
  have owned := ((law.2 _ _ _ _).2 _ run).privatePage
  rw [absent] at owned
  cases owned

theorem full (law : Law) {x p s} (ok : Bound x p .insert true s) :
    ¬Bound x p .insert false s := by
  intro noRoom
  have privatePage := ((law.2 _ _ _ _).2 _ ok).privatePage
  have after := noRoom.gate
  rw [privatePage] at after
  have pc := noRoom.target
  rw [← after] at pc
  cases pc

-- The visitor reaches the mutable-page call at block two.
-- Block three is the failed private-page assertion.
theorem visitor :
    destination (finish .visit true true) = some 2 ∧
    destination (finish .visit false true) = some 3 :=
  ⟨rfl, rfl⟩

end MVCC.EditFrames.Client
