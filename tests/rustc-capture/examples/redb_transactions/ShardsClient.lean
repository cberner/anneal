-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Shards

namespace MVCC.Shards.Client
open BitmapOps

-- Same shard AND same filter bit. Removing 2 must leave its neighbor
-- writable. Draining then leaves a stale hit for both numbers.
def two := insert (insert empty 2) 571970
def one := (remove two 2).2
def zero := (take one).2

theorem collision :
    shard 2 = shard 571970 ∧ hash 2 = hash 571970 ∧
    (remove two 2).1 = true ∧ contains one 2 = false ∧
    contains one 571970 = true ∧ atBit zero.filter (hash 2) = true ∧
    contains zero 571970 = false ∧ (remove zero 2).1 = false :=
by
  have keep (a : State) (p q : Nat) (eq : hash p = hash q)
      (hit : contains a q = true) : atBit (take a).2.filter (hash p) = true := by
    change atBit a.filter (hash p) = true
    rw [eq]
    unfold contains at hit
    split at hit
    · assumption
    · cases hit
  exact ⟨rfl, rfl, rfl, rfl, rfl, keep one 2 571970 rfl rfl, rfl, rfl⟩

theorem stale (law : Law) (id : Nat) :
    let l := (((Ledger.empty id).insert hash 2).insert hash 571970).remove 2
    (take one).1.Perm [571970] ∧ Matches zero l.drain ∧
    l.drain.uncommitted hash 2 = some false ∧
    l.drain.retire 571970 = some .deferred := by
  intro l
  have next := law.2.2
  have first := (((next _ _ (law.2.1 id)).2 2).2.2.1 rfl)
  have both := ((next _ _ first).2 571970).2.2.1 rfl
  have rest : Matches one l := ((next _ _ both).2 2).2.2.2.1
  let ⟨permuted, valid⟩ := (next one l rest).1
  have result := (next zero l.drain valid).2
  exact ⟨permuted, valid, (result 2).1, (result 571970).2.2.2.2⟩

end MVCC.Shards.Client
