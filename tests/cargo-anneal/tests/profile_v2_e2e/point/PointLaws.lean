-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PointSpec
import LookupVerify
import LookupFields
import OffsetBranch
import Lex
import WordOrder
import SeparatorKeys

namespace Point
open Spec

theorem shortened : Shortened := by
  intro a b lt k c l r ks js left right alive low high p page used fields
  have liveLeft : live l :=
    fun v hv => alive v (List.mem_append_left _ hv)
  have part := ((Separator.routes lt).2.2.2 c l r ks js
    left right liveLeft low high).2
  let ⟨i, hit, v, atChild, branch, same⟩ :=
    (routing false (ByteKeys.total c)).2 p page (l ++ r)
      (ks ++ k :: js) used fields part alive k
  have atKey : (ks ++ k :: js)[ks.length]? = some k := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have index := branch.2.2.2.1 ks.length atKey
  subst i
  have found := branch.1.2.1.mpr atKey
  subst hit
  exact ⟨v, atChild, branch, same⟩

theorem comparators : Comparators := by
  refine ⟨ByteKeys.byte_law, ?_, ?_⟩
  all_goals
    constructor
    · intro a b
      exact .cut ⟨_, _, _, _, rfl, rfl, rfl, rfl, .done rfl rfl⟩
    · intro a b ha hb x y
      rw [WordOrder.numbers ha hb]
      exact ⟨.check rfl ha (.jump rfl (.jump rfl (.done rfl rfl))),
        .check rfl hb (.jump rfl (.jump rfl (.done rfl rfl))),
        .call rfl (.call rfl
          (.cut ⟨_, _, _, _, rfl, rfl, rfl, rfl, .done rfl rfl⟩))⟩

theorem production : Production :=
  ⟨code, ⟨accessors, offsets, comparators, childDecoder⟩, shortened,
    fun _ _ _ types order => lookupLaw types order,
    fun c => lookupLaw ⟨rfl, rfl⟩ (WordOrder.total { c with valueWidth := some 8 }),
    fun c => lookupLaw ⟨rfl, rfl⟩
      (ByteKeys.total { c with keyWidth := none, valueWidth := none })⟩

end Point
