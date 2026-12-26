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

namespace Branch
open Trusted.MirAst Trusted.MirSemantics

abbrev pageDef := 0
abbrev pageBody := Captured.body_0
abbrev pageTy := Captured.ty_2
abbrev pageTry := Captured.ty_5
abbrev pageErr := Captured.ty_1
abbrev inputTag : TbTagVal := .seq (List.replicate 8 .none)

end Branch
