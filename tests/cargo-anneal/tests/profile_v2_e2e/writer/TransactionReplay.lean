-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionPins
import TransactionGrowth
import TransactionTimeline
import TransactionRoutes
import TransactionVisibility
import TransactionRead
import TransactionReplaceCheck
import TransactionDirectoryCheck
import SliceInsertCheck

-- No hypothesized worker results. Check both insertions and the
-- in-place directory update, including allocation with and without
-- growth, late outcomes and cursor replies after the parent drops.
theorem TransactionReplay.checked :
    TransactionPins.Witness ∧ TransactionGrowth.Witness ∧ TransactionHistory.Witness ∧
    TransactionTimeline.Witness ∧
    TransactionFill.Paths ∧ TransactionDurable.Witness ∧ TransactionRead.Witness ∧
    TransactionRoutes.Witness := by
  have directory := TransactionCreate.checked TransactionDirectory.inserted
  have row := TransactionInsert.checked FirstInsert.checkedSlices
  have past := (TransactionFill.step directory row).1
  exact ⟨TransactionPins.checked, TransactionGrowth.checked row,
    TransactionHistory.schedule directory row,
    TransactionTimeline.schedule directory row,
    TransactionFill.paths past TransactionReplace.replaced,
    TransactionDurable.schedule past TransactionReplace.replaced,
    TransactionRead.schedule past TransactionReplace.replaced,
    TransactionRoutes.checked directory row TransactionReplace.replaced⟩
