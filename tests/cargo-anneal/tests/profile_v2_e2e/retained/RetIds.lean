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

abbrev retainId := 0
abbrev retainBody := body_0

abbrev callbackId := 1
abbrev callbackBody := body_1

abbrev lengthPairsId := 3
abbrev lengthPairsBody := body_3

abbrev lengthValuesId := 4
abbrev lengthValuesBody := body_4

abbrev lengthKeysId := 5
abbrev lengthKeysBody := body_5

abbrev valueEndId := 6
abbrev valueEndBody := body_6

abbrev valueStartId := 7
abbrev valueStartBody := body_7

abbrev accessorStruct := ty_0
abbrev closureTy := ty_1
abbrev retTy := ty_2
abbrev mapTy := ty_3
abbrev iterTy := ty_4

/-- Select the real program entry while reusing proofs of common
callee bodies and their frame transitions. -/
class UnitEntry where
  id : Nat

abbrev selected [entry : UnitEntry] : Trusted.MirAst.Program :=
  { program with entryDefId := entry.id }

end Removals
