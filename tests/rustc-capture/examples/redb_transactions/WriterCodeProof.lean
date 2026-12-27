-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterCode

namespace MVCC.WriterCode

theorem acquire : Acquire := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem checkId : CheckId := ⟨rfl, rfl, rfl⟩
theorem roots : Roots := ⟨rfl, rfl, rfl, rfl⟩
theorem initialized : Initialize := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem released : Release := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem law : Law := ⟨acquire, checkId, roots, initialized, released⟩

end MVCC.WriterCode
