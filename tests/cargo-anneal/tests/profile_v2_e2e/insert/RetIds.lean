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

abbrev retainId := 1
abbrev retainBody := body_1

abbrev callbackId := 5
abbrev callbackBody := body_5

abbrev lengthPairsId := 6
abbrev lengthPairsBody := body_6

abbrev lengthValuesId := 11
abbrev lengthValuesBody := body_11

abbrev lengthKeysId := 12
abbrev lengthKeysBody := body_12

abbrev valueEndId := 10
abbrev valueEndBody := body_10

abbrev valueStartId := 14
abbrev valueStartBody := body_14

abbrev singleLargeId := 0
abbrev singleLargeBody := body_0

abbrev totalLengthId := 4
abbrev totalLengthBody := body_4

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
