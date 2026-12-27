-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditCode

namespace MVCC.EditCode

theorem space : Space := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem inPlace : InPlace := ⟨rfl, rfl⟩
theorem patch : Patch := ⟨rfl, rfl, rfl⟩
theorem parent : Parent := ⟨rfl, rfl, rfl, rfl⟩
theorem rebuild : Rebuild := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem delete : Delete := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem replaceChild : ReplaceChild := ⟨rfl, rfl, rfl, rfl⟩
theorem singleRetirement : SingleRetirement := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro allow own key plan rebuild
  cases allow <;> cases own <;> cases key <;> cases plan <;>
    first | rfl | cases rebuild

theorem retirement : Retirement :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, singleRetirement⟩
theorem inventory : Inventory :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem law : Law :=
  ⟨space, inPlace, patch, parent, rebuild, delete, replaceChild, retirement, inventory⟩

end MVCC.EditCode
