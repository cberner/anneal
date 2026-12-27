-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PathCode

namespace MVCC.PathCode

theorem rootPath : RootPath := ⟨rfl, rfl, rfl⟩
theorem childPath : ChildPath := ⟨rfl, rfl, rfl⟩
theorem reservation : Reservation :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem assertPath : AssertPath := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem guards : Guards := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem checksums : Checksums := ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem visit : Visit := ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
theorem inventory : Inventory := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem law : Law :=
  ⟨rootPath, childPath, reservation, assertPath, guards, checksums, visit, inventory⟩

end MVCC.PathCode
