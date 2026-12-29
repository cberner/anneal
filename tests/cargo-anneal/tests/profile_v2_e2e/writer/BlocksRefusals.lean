-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BlocksPaths
import BlocksFront

namespace Miss
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend)
open Hit (engine c image before body held resolve resume)
open Descent.Client
open Update.Descent

-- Require the inner call regardless of the outer value. Both
-- register zero reads happen to be identical on this input.
private theorem needed {r : Blocks.Sample} (ok : Agrees [outer, r]) :
    r.visits = inner.visits ∧ r.exit = inner.exit ∧
      r.slot = some unchanged := by
  have original : Blocks.Local lower inner :=
    (agrees.1.2 lower (fun _ => some []) ⟨rfl, rfl⟩).1
  have other : Blocks.Local lower r :=
    (ok.1.2 lower (fun _ => some []) ⟨rfl, rfl⟩).1
  have step : Frame.Executes lower unchanged := replayed.1.2.1
  exact other.exactPath original step

-- Swapping two of the real branch targets preserves the count
-- of blocks and both replies, and still visits the return.
example : ¬ Agrees [outer,
    { inner with visits := [0, 1, 2, 3, 4, 5, 6, 7, 23, 19, 20] }] := by
  intro ok
  cases (needed ok).1

example : ¬ Agrees [outer,
    { inner with visits := [0, 1, 2, 3, 4, 5, 6, 7, 19, 20] }] := by
  intro ok
  cases (needed ok).1

example : ¬ Agrees [outer, { inner with slot := some unit }] := by
  intro ok
  cases (needed ok).2.2

example : ¬ Agrees [outer, { inner with slot := none }] := by
  intro ok
  cases (needed ok).2.2

-- A stack pop at any other terminator is insufficient.
example : ¬ Agrees [outer, { inner with exit := some 19 }] := by
  intro ok
  cases (needed ok).2.1

end Miss
