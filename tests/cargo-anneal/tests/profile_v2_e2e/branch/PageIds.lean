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

abbrev pageDef := 16
abbrev pageBody := Captured.body_16
abbrev pageTy := Captured.ty_1
abbrev pageTry := Captured.ty_38
abbrev pageErr := Captured.ty_35
abbrev inputTag : TbTagVal := .none

end Branch
