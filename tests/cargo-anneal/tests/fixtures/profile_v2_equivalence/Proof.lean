-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Expected
import Anneal.AutoV2
import Anneal.EquivV2

namespace Proof

open Anneal.EquivV2 Anneal.EquivV2.Direct

-- One evaluation for all bodies would need more memory.
theorem safe : Anneal.AutoV2.autoProgram Captured.program = true :=
  Anneal.AutoV2.autoProgram_each (by decide +kernel)
    (by repeat (first | exact .nil | refine .cons (by decide +kernel) ?_))

/-- All pairs of functions are in one program. -/
theorem build :
    Trusted.MirSemantics.SameBuildV2 Captured.program Captured.program :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `lookup` panics for some arguments for which `lookup_or_zero` returns, so it
cannot take its place. -/
theorem lookup_or_zero_is_not_replaced :
    autoReplaces Captured.program "rust-path-v1::lookup_or_zero"
      Captured.program "rust-path-v1::lookup" = false := by
  decide +kernel

/-- `find` calls `weight` for more words, and this call may panic. -/
theorem find_reordered_is_not_replaced :
    autoReplaces Captured.program "rust-path-v1::Rows::find_reordered"
      Captured.program "rust-path-v1::Rows::find" = false := by
  decide +kernel

/-- Each round of the loop changes the field that is read before the loop. -/
theorem double_is_not_replaced :
    autoReplaces Captured.program "rust-path-v1::Rows::double"
      Captured.program "rust-path-v1::Rows::double_stale" = false := by
  decide +kernel

/-- `crop` and `crop_hoisted` take the reference to `columns` in different
places. -/
theorem crop_needs_direct :
    autoReplaces Captured.program "rust-path-v1::Rows::crop"
      Captured.program "rust-path-v1::Rows::crop_hoisted" = false := by
  decide +kernel

/-- `crop_others` leaves out a row. -/
theorem crop_is_not_replaced :
    autoSame (direct Captured.program "rust-path-v1::Rows::crop")
      (direct Captured.program "rust-path-v1::Rows::crop_others") 0 0 =
        false := by
  decide +kernel

/-- `exchange_alone` swaps nothing if there is a `rest`. -/
theorem exchange_is_not_replaced :
    autoReplaces Captured.program "rust-path-v1::Split::exchange"
      Captured.program "rust-path-v1::Split::exchange_alone" = false := by
  decide +kernel

/-- `cost_left` ignores its second argument. -/
theorem cost_is_not_replaced :
    autoSame (direct Captured.program "rust-path-v1::cost")
      (direct Captured.program "rust-path-v1::cost_left") 0 0 = false := by
  decide +kernel

/-- `add_pairs` leaves out a word. -/
theorem add_is_not_replaced :
    autoReplaces Captured.program "rust-path-v1::add"
      Captured.program "rust-path-v1::add_pairs" = false := by
  decide +kernel

public theorem verify : Expected.claim :=
  ⟨rfl, Anneal.AutoV2.programVerified_auto safe
    ⟨replaces_auto safe safe build (by decide +kernel),
      replaces_auto safe safe build (by decide +kernel),
      replaces_auto safe safe build (by decide +kernel),
      replaces_auto safe safe build (by decide +kernel),
      replaces_auto safe safe build (by decide +kernel),
      replaces_auto safe safe build (by decide +kernel),
      replaces_auto safe safe build (by decide +kernel),
      replaces_direct_auto (by decide +kernel) safe safe (by decide +kernel)
        (by decide +kernel) build (by decide +kernel),
      replaces_auto safe safe build (by decide +kernel),
      replaces_auto safe safe build (by decide +kernel),
      replaces_auto safe safe build (by decide +kernel),
      replaces_auto safe safe build (by decide +kernel),
      replaces_auto safe safe build (by decide +kernel),
      replaces_direct_auto (by decide +kernel) safe safe (by decide +kernel)
        (by decide +kernel) build (by decide +kernel),
      replaces_auto safe safe build (by decide +kernel),
      replaces_auto safe safe build (by decide +kernel)⟩⟩

end Proof
