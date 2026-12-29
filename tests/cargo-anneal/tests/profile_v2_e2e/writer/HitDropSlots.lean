-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HitDropEntry
import SlotScan

namespace Hit.Drop
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

noncomputable def compact := SlotScan.start WriteSeq.body_136 args

theorem slots : initial = compact := (SlotScan.exactStart _ _).symm

end Hit.Drop
