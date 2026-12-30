-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicAnswers

namespace MVCC.PublicAnswers.Client
open Isolation PublicMap PublicIsolation QueryCalls
open GuardOps (State)

theorem missing {f : File} {x : State} {s r} (answers : Answers f x s r)
    (absent : bindingAt f x = none) (q : Query) (ok : Request q) (a : Answer) :
    ¬Reply f s r q a := by
  intro result
  have hit := ((answers.2 q ok a).mp result).1
  rw [absent] at hit
  cases hit

theorem emptyPoint {f : File} {x : State} {s r} (answers : Answers f x s r)
    (emptyTable : bindingAt f x = some none) (rows : x.current.user.data = []) :
    Reply f s r (.point []) (.point none) := by
  apply (answers.2 (.point []) (by change (0 : Nat) < 2 ^ 63; decide) _).mpr
  rw [emptyTable, rows]
  exact ⟨rfl, rfl⟩

end MVCC.PublicAnswers.Client
