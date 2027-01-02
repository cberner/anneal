-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiSpec
import TableApiRead
import TableApiSession
import TableApiPop
import TableApiEdit

namespace TableApi
open Spec Dispatch Point

private theorem linked (tb : Bool) : Overlap.Linked tb := by
  cases tb <;> exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem sameHead {α : Type} {x : α} {xs ys : List α} (rest : xs = ys) :
    x :: xs = x :: ys :=
  congrArg (List.cons x) rest

-- Compare the instance tables one row at a time so the proof does not
-- elaborate every captured body in one kernel reduction.
private theorem subjects : Subjects := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, linked⟩
  all_goals
    repeat' apply sameHead
    rfl

theorem law (edit : Update.Production) (runs : Update.Native) : Law :=
  let pops := Pop.law edit runs
  ⟨subjects, readLaw, openLaw, rangeLaw, boundLaw, cursorLaw, editLaw, pops,
    Pop.progress edit pops, session⟩

end TableApi
