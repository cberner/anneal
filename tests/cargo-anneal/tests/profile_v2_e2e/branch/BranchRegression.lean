-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchResult
public import BranchExample

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.KeyOrder

namespace Regression

/-- A query pointing to the page's own tag byte (2) falls between the two
variable-width separators. Exhaustion chooses the second child. -/
theorem exhausted :
    ∃ v, Caller.Returns (entryProgForBody program 1) (sample false).input (answer 1 v) ∧
      represents 7 v := by
  let ⟨v,p,run,_,selected,shape⟩ := child_for_key_exact false (sample false)
    (accepted false) (page false) (fun h => by cases h)
  have eq : some 7 = some p := selected
  rw [← Option.some.inj eq] at shape
  exact ⟨v,run,shape⟩

/-- Two actual u64 comparisons reach the first child. The second comparison
reads the same key on both sides. -/
theorem hit :
    ∃ v, Caller.Returns (entryProgForBody program 2) (sample true).input (answer 0 v) ∧
      represents 5 v := by
  let ⟨v,p,run,_,selected,shape⟩ := child_for_key_exact true (sample true)
    (accepted true) (page true) (WidthOk.fixed (page true).decoded rfl rfl)
  have eq : some 5 = some p := selected
  rw [← Option.some.inj eq] at shape
  exact ⟨v,run,shape⟩

end Regression
end Branch
