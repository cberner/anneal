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

abbrev keyStartId := 9
noncomputable abbrev keyStartBody := body_9

abbrev keyEndId := 8
noncomputable abbrev keyEndBody := body_8

abbrev countId := 2
noncomputable abbrev countBody := body_2

abbrev sectionId := 10
noncomputable abbrev sectionBody := body_10

end Search
