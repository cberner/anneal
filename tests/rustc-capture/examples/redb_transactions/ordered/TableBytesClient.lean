-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableBytes

namespace MVCC.TableBytes.Client
open Spec

-- A nonzero order and region exercise both shifts. The header count
-- wins over the earlier table_length, even if they disagree.
theorem realFields (law : Law) :
    read (live 90 ⟨2, 4, 3⟩ 7 5) = some (some ⟨1729382256912367620, 7, 5⟩) ∧
    ¬ Pages.Separate (number ⟨2, 4, 3⟩) (number ⟨2, 35, 0⟩) := by
  refine ⟨law.2.2.2.2.2 _ ⟨2, 4, 3⟩ _ _ (by unfold Page.valid; decide)
    (by decide) (by decide), ?_⟩
  intro clear
  have apart := (law.2.2.2.1 ⟨2, 4, 3⟩ ⟨2, 35, 0⟩
    (by unfold Page.valid; decide) (by unfold Page.valid; decide)).mp clear
  exact (by unfold separate; decide : ¬ separate ⟨2, 4, 3⟩ ⟨2, 35, 0⟩) apart

theorem distinguish :
    read empty = some none ∧ read (4 :: empty.tail) = none ∧
    read (empty.dropLast ++ [0]) = none := by
  exact ⟨rfl, rfl, rfl⟩

end MVCC.TableBytes.Client
