-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReadService

namespace MVCC.ReadService.Client
open GuardOps ReaderLive

-- A get_page failure after pinning is visible as a construction
-- error. It cannot be paired with an allocation error or with an
-- apparent success on a nonempty directory.
theorem page {x : State} (present : x.current.user.root.isSome = true) (law : Law) :
    ∃ s, Completed x s (.build false) ∧
      ¬Bound x s (.build true) ∧ ¬Bound x s (.early .snapshot) := by
  have code : Replies.attempt ⟨false, false, true⟩ x = .build false := by
    rw [Replies.attempt, present]
    rfl
  have check := law.2.2 x ⟨false, false, true⟩
  rw [code] at check
  obtain ⟨⟨s, seen⟩, result⟩ := check
  exact ⟨s, seen, (fun success => by cases (result _ seen).2 _ success),
    fun failed => by cases (result _ seen).2 _ failed⟩

theorem absent {x : State} (empty : x.current.user.root = none) (bad : Bool) :
    Replies.attempt ⟨false, false, bad⟩ x = .build true := by
  rw [Replies.attempt, empty]
  rfl

theorem atLimit {x : State}
    (full : count x + persistent x = 18446744073709551615) (law : Law) (s ok) :
    ¬ Returns x s (.build ok) := by
  intro checked
  have less := ((law.2.1 _ _ _).mp checked).2
  exact Nat.lt_irrefl _ (full ▸ show count x + persistent x < 18446744073709551615 from less)

end MVCC.ReadService.Client
