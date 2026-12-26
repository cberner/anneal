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

abbrev countId := 3
abbrev countBody := body_3

abbrev keyEndId := 13
abbrev keyEndBody := body_13

abbrev keyStartId := 15
abbrev keyStartBody := body_15

abbrev sectionId := 16
abbrev sectionBody := body_16

noncomputable abbrev u16ResultTy := (Trusted.MirSemantics.getElem? body_8.locals 31).getD .unsupported

abbrev leafConstructorId := 8
noncomputable abbrev leafConstructorBody := body_8
abbrev leafConstructorRoot := 2

end Search
