-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeStorage

namespace MVCC.TreeStorage.Client
open Spec TableBytes

-- The only row has an empty key and an empty value. The two column
-- ends coincide at byte twelve. An empty tree has a different header.
def disk : MVCC.Store := fun n =>
  if n = 0 then some [1, 0, 1, 0, 12, 0, 0, 0, 12, 0, 0, 0] else none
def root : Root := some ⟨0, 0, 1⟩
def table : View := ⟨⟨0, 0, 0⟩, [], [([], [])]⟩

theorem placed (lt : Bytes → Bytes → Prop) :
    Holds ⟨12, none, none, lt⟩ disk root 0 (some table) := by
  refine ⟨⟨rfl, by decide, rfl⟩, ?_, by decide⟩
  refine ⟨rfl, by decide, by decide, List.Pairwise.cons ?_ .nil,
    ?_, ?_, 0, ⟨by decide, by decide, by decide⟩,
    (by decide : 0 < 12), [], ?_, ?_, ?_⟩
  · intro _ m
    cases m
  · change 12 + 0 < 4294967296
    decide
  · change 12 + 0 < 4294967296
    decide
  · change store disk table.root =
      some (image ⟨12, none, none, fun _ _ => False⟩ 0 table.rows ++ [])
    decide
  · change 12 = 12 * 2 ^ 0
    rfl
  · change 12 < 18446744073709551616
    decide

theorem recovered (law : Law) (lt : Bytes → Bytes → Prop) :
    decodeTree ⟨12, none, none, lt⟩ disk root 3 = some (some table) ∧
    ¬ Holds ⟨12, none, none, lt⟩ disk (some ⟨0, 0, 0⟩) 0 (some table) :=
  ⟨(law _ _ _ _ _ (placed lt)).1 3 (by decide), fun h =>
    Nat.zero_ne_one h.1.2.2⟩

end MVCC.TreeStorage.Client
