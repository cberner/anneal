-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FirstInsertStart
import VersionedSpec

namespace FirstInsert
open Spec Dispatch PageLog Update Update.Machine Descent.Versioned
open WriterPage (page)
open Direct.Example (Cache backend initialCache)

-- Publishing identical bytes with the same live pages can still
-- produce another private version. The backend permits both.
private noncomputable def other := { store false true with flag := false }

example :
    backend.publish initialCache page (some (image false)) other ∧
    backend.read other = backend.read (store false true) ∧
    backend.live other = backend.live (store false true) ∧
    ¬Returned backend (c false) (schedule false) (history false) other := by
  refine ⟨⟨rfl, rfl⟩, rfl, rfl, ?_⟩
  intro seen
  have bad : false = true := congrArg Cache.flag seen.2
  cases bad

-- Equality of versions alone cannot replace a missing publication.
example : ¬Returned backend (c false) (schedule false)
    { history false with writes := [] } (store false true) := by
  intro seen
  have bad : 1 ≤ 0 := seen.1.2.1
  cases bad

private noncomputable def later : Cache :=
  ⟨put (store false true).read page none, put (store false true).live page none, false⟩

noncomputable def extended : Payment.History Cache :=
  ⟨fun i => if i < 2 then (history false).state i else later,
   [(page, some (image false)), (page, none)]⟩

-- A later call can retire this page. Only the prefix belongs to
-- the insertion. Do not identify its return with the last version.
theorem retiredAfter : extended.Valid backend ∧
    Returned backend (c false) (schedule false) extended (store false true) ∧
    ¬Returned backend (c false) (schedule false) extended (extended.state 2) := by
  refine ⟨?_, ⟨⟨Nat.zero_le _, by decide, rfl⟩, rfl⟩, ?_⟩
  · intro i p out eq
    cases i with
    | zero => cases eq; exact ⟨rfl, rfl⟩
    | succ i =>
      cases i with
      | zero => cases eq; exact ⟨rfl, rfl⟩
      | succ => cases eq
  · intro seen
    have bad : false = true := congrArg Cache.flag seen.2
    cases bad

-- The whole log cannot be charged to the first insertion. Check only
-- the write at index zero, using the same state function throughout.
example : extended.accepts backend (c false) (schedule false) = false := rfl

theorem prefixReady : (task false).Prepared (method false) backend
    { extended with writes := (history false).writes } := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro i p out seen
  cases i with
  | zero => cases seen; exact ⟨rfl, rfl⟩
  | succ => cases seen

end FirstInsert
