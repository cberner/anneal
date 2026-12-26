-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Captured

@[expose] public section

namespace Search
open Captured

abbrev keyStartId := 28
noncomputable abbrev keyStartBody := body_28

abbrev keyEndId := 29
noncomputable abbrev keyEndBody := body_29

abbrev countId := 23
noncomputable abbrev countBody := body_23

abbrev sectionId := 30
noncomputable abbrev sectionBody := body_30

noncomputable abbrev u16ResultTy := (Trusted.MirSemantics.getElem? body_9.locals 32).getD .unsupported

abbrev leafConstructorId := 14
noncomputable abbrev leafConstructorBody := body_14
abbrev leafConstructorRoot := 14

end Search
