-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-assumes a single ExclusiveWriter database without reentry or recovery.
-- anneal-assumes valid Rust moves, retags and lifetimes on observed paths.
-- anneal-assumes normal primitive calls, no overflow and no failed assertions.
-- anneal-assumes coherent whole-page I/O and the supplied storage replies.
-- anneal-assumes faithful Arc, Mutex, collection and dynamic dispatch effects.
-- anneal-assumes the caller's primitive frames on each executed MIR step.
-- anneal-assumes normalized page numbers and the initial free bitmap geometry.
-- anneal-assumes tree calls report the actual bytes and page lineage.

prelude
import TxSpec

namespace Spec
def specs := TxSpec.specs
end Spec
