-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimPolicy
import FreeTailClient

namespace MVCC.TrimPolicy.Client

-- Exactly half of a five-page region passes the rounded threshold.
-- Moving a single hole to the end of a full region cannot suffice.
example : reduceBy false ⟨0, 5, 8, 3⟩ 2 = 1 := rfl
example : reduceBy false ⟨0, 5, 8, 3⟩ 1 = 0 := rfl
example : reduceBy true ⟨0, 5, 8, 3⟩ 1 = 1 := rfl
example : reduceBy true ⟨0, 5, 8, 3⟩ 5 = 4 := rfl
example : reduceBy true ⟨0, 1, 8, 3⟩ 1 = 0 := rfl
example : reduceBy false ⟨1, 3, 8, 3⟩ 3 = 3 := rfl
example : smaller ⟨1, 3, 8, 3⟩ 3 = ⟨0, 8, 8, 3⟩ := rfl
example : smaller ⟨0, 8, 8, 3⟩ 2 = ⟨0, 6, 8, 3⟩ := rfl

end MVCC.TrimPolicy.Client
