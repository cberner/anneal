-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReservationClient
import BitmapPoolProof

namespace MVCC.Reservation
open BitmapOps BitmapPool Pages

variable {s : Store} {start a b : Grid} {initial held : Pool}
  {p q : M1.Page} {r d n : Nat} {grow low : Bool}

theorem Take.walk (hit : Take a p b) (past : Walk s start initial a held) :
    Walk s start initial b (p :: held) := by
  induction hit with
  | hit found => exact .next past (.take found)
  | split _ ih => exact .next ih .split

theorem Grow.walk (more : Grow s a grow b) : Walk s a [] b [] := by
  induction more with
  | same => exact .nil
  | more _ fresh install ih => exact install.walk (ih.next (.grow fresh))

theorem Rank.walk (race : Rank a r d n p b) (past : Walk s start initial a held) :
    Walk s start initial b (p :: held) := by
  induction race with
  | initial first => exact first.walk past
  | improve _ _ candidate _ release ih => exact release.walk ((candidate.walk ih).next .choose)
  | retain _ _ candidate _ release ih => exact release.walk (candidate.walk ih)

theorem Split.walk (split : Split a p b q) (past : Walk s start initial a (p :: held)) :
    Walk s start initial b (q :: held) := by
  induction split with
  | done => exact past
  | divide _ ih => exact ih (past.next .split)

theorem Take.room (hit : Take a p b) : ∃ q, used a q = false := by
  induction hit with
  | hit found => exact ⟨_, leafHit _ _ 0 _ found⟩
  | split _ ih => exact ih

theorem Rank.room (best : Rank a r d n p b) : ∃ q, used a q = false := by
  induction best with
  | initial first => exact first.room
  | improve _ _ _ _ _ ih | retain _ _ _ _ _ ih => exact ih

theorem law : Law := by
  constructor
  · rintro arena a grow low p b free ⟨mid, growth, pick, tables⟩
    refine ⟨?_, tables⟩
    cases pick with
    | normal hit => exact hit.walk growth.walk
    | lowest best cut => exact cut.walk (best.walk growth.walk)
  · rintro s a low p b free ⟨mid, growth, pick, _⟩
    cases growth
    cases pick with
    | normal hit => exact hit.room
    | lowest best _ => exact best.room

end MVCC.Reservation
