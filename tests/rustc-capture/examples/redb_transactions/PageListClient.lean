-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageListCodec

namespace MVCC.PageListCodec.Client

-- Two order-one pages differing only in reserved bits. The byte
-- after the last whole entry is outside the range selected by get.
def padded : Blob := [2, 0, 3, 0, 0, 0, 0, 0, 0, 8,
  3, 0, 8, 0, 0, 255, 255, 15, 99]

theorem decode :
    pages [] = none ∧ pages [1] = none ∧ pages [1, 0, 5] = none ∧
    pages [0, 0] = some [] ∧ pages padded =
      some [576460752303423491, 576460752303423491] ∧
    stored [] padded = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end MVCC.PageListCodec.Client
