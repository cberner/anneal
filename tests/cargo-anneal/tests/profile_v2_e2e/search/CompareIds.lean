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

abbrev sliceCmpId := 19
noncomputable abbrev sliceCmpBody := body_19
abbrev wordCmpId := 20
noncomputable abbrev wordCmpBody := body_20
abbrev wordDecodeId := 27
noncomputable abbrev wordDecodeBody := body_27

end Search
