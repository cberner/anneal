-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReplacePage
import UpdateResult
import WordOrder
import RedbKernel

namespace Replace
open WriterPage (page)
open Spec Update
open Hit (c key row)

def next : View :=
  ⟨page, [], [row 0 8, row 1 FirstInsert.valueWord, row 2 9]⟩
def store : Store := PageLog.put (fun _ => none) page (some result)

-- Read the new image using the same layout and key order as the old
-- one. Both the lookup for this key and every other lookup follow
-- from the map law for this concrete edit.
theorem updated : Output true c compareWords Hit.db 0 (some Hit.tree)
    key (some value) (some (little 8 9)) store (some (page, 999)) 3 := by
  have post : Valid c store 0 (some next) :=
    ⟨rfl, Hit.three store FirstInsert.valueWord (by rfl)⟩
  have pre : Valid c Hit.db 0 (some Hit.tree) := ⟨rfl, Hit.valid⟩
  refine output true (WordOrder.total { Hit.base with valueWidth := some 8 })
    pre post rfl rfl (by decide) ?_ ?_ <;> redb_kernel_refl

end Replace
