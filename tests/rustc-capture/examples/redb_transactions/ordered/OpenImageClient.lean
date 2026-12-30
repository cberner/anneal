-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OpenImage

namespace MVCC.OpenImage.Client
open GuardOps ReaderLive

theorem noPage (law : Law) (x : State) (empty : x.current.user.root = none) :
    ¬∃ i : Sample, Started x i (.build false) := by
  intro attempted
  have possible := ((law.1 x _).mp attempted).1
  change x.current.user.root.isSome = true ∨ false = true at possible
  rw [empty] at possible
  rcases possible with bad | bad <;> cases bad

theorem early (law : Law) (x : State) :
    (∃ i : Sample, Started x i (.early .tracker)) ∧
    (∃ i : Sample, Started x i (.early .snapshot)) :=
  ⟨(law.1 _ _).mpr ⟨trivial, trivial⟩, (law.1 _ _).mpr ⟨trivial, trivial⟩⟩

end MVCC.OpenImage.Client
