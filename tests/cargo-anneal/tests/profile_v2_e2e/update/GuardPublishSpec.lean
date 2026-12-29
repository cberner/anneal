-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardRemoveSpec

namespace Update.Guard
open Spec TreeFlow PageLog

-- The old bytes are still the contents of the writable page when
-- the guard drops. The pending request and the destructor name the
-- same singleton. The erasure uses its original key and value ranges.
noncomputable def erased (c : Config) (page : Bytes) (i : Nat) :=
  LeafErase.removeRanges true c (LeafEdit.count page)
    (LeafEdit.total c page) (collect c page [i]) page

def Pending (c : Config) (j : RemovePath.Job) (held db : Store) :=
  ∃ i, j.a.ids = [i] ∧
    j.pending = [⟨j.a.p, .erase j.xs [i] true⟩] ∧
    held j.a.p = some j.a.page ∧ 1 < j.xs.length ∧
    db = PageLog.put held j.a.p (some (erased c j.a.page i)) ∧
    collect c j.a.page [i] = LeafErase.plan c j.xs [i] ∧
    Spec.leaf c held j.a.p j.xs ∧
    (EraseTrace.SingleLaw → EraseTrace.Result true c j.a.p j.xs [i] j.a.page ∧
      EraseTrace.SinglePlan c j.xs i j.a.page)

-- Expose the service state at public return and at guard release.
-- No standard-library or backend contract can supply a second erase.
def Published (c : Config) (j : RemovePath.Job) (d : Directory) (s : Store)
    (rs : List Request) (db : Store) :=
  ∃ held, PageLog.execute c s rs = some held ∧
    PageLog.execute c held j.pending = some db ∧
    (j.delayed = false → db = held) ∧ (j.delayed = true → Pending c j held db) ∧
    ∀ (σ : Type) (a : Direct.Backend σ), a.Contract c →
      ∀ x, a.read x = s → a.Tracks x d → ∀ y,
        Direct.Run a c x (rs ++ j.pending) y →
        ∃ z, Direct.Run a c x rs z ∧ a.read z = held ∧ Direct.Run a c z j.pending y ∧
          (j.delayed = false → z = y) ∧
          (j.delayed = true → a.publish z j.a.p (db j.a.p) y)

end Update.Guard
