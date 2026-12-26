-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafIds

@[expose] public section

namespace Removals
open Captured

abbrev valueEndId := 26
abbrev valueEndBody := body_26

abbrev valueStartId := 25
abbrev valueStartBody := body_25

abbrev accessorStruct := ty_34

/-- Select the real program entry while reusing proofs of common
callee bodies and their frame transitions. -/
class UnitEntry where
  id : Nat

abbrev selected [entry : UnitEntry] : Trusted.MirAst.Program :=
  { program with entryDefId := entry.id }

end Removals
