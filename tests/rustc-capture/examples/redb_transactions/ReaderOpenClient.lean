-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderOpen
import ReaderProof

namespace MVCC.ReaderOpen.Client

open Readers ReaderCounts
variable {M : Type}

-- A different directory remains durable. Both successful acquisitions
-- must pick the pending secondary even when the primary already has
-- readers. They receive different guard allocations for the same id.
theorem duplicate (law : Law) (slots : Bool → Version M) (primary : Bool)
    (r : Readers M) (p : Other) (hr : Valid r) :
    let h : Header M := ⟨slots, primary, true⟩
    let s := (slots (!primary)).user
    let t := install r s
    let u := install t s
    beginRead h p (live r p) true = some (some s, live t p) ∧
      beginRead h p (live t p) true = some (some s, live u p) ∧
      Has u r.next (first r) s ∧ Has u t.next (first t) s ∧
      r.next ≠ t.next ∧ count u s.id = count r s.id + 2 := by
  intro h s t u
  have a := (law.2.2.2 M h p r hr).2.1 true (.inr rfl)
  have b := (law.2.2.2 M h p t a.2.2.1).2.1 true (.inr rfl)
  have eq1 : count t s.id = count r s.id + 1 := a.2.2.2.2.2.2.1.1
  have eq2 : count u s.id = count t s.id + 1 := b.2.2.2.2.2.2.1.1
  exact ⟨a.1, b.1, b.2.2.2.2.2.1 _ _ _ a.2.2.2.2.1, b.2.2.2.2.1,
    Nat.ne_of_lt (Nat.lt_succ_self _), eq2.trans (congrArg Nat.succ eq1)⟩

-- A root page fault after pinning leaves no reader. With no root the
-- fetch is skipped and the same storage service need not be healthy.
theorem readFault (law : Law) (h : Header M) (r : Readers M) (p : Other)
    (hr : Valid r) :
    match (latest h).user.root with
    | none => Success h p r false
    | some _ => beginRead h p (live r p) false = some (none, live r p) := by
  have paths := law.2.2.2 M h p r hr
  cases e : (latest h).user.root with
  | none => exact paths.2.1 false (.inl e)
  | some root => exact paths.2.2 (by rw [e]; intro bad; cases bad)

end MVCC.ReaderOpen.Client
