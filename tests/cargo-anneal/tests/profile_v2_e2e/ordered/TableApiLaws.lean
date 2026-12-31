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

theorem law (edit : Update.Production) (runs : Update.Native) : Law :=
  let pops := Pop.law edit runs
  ⟨⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, linked⟩, readLaw, openLaw, rangeLaw,
    boundLaw, cursorLaw, editLaw, pops, Pop.progress edit pops, session⟩

end TableApi
