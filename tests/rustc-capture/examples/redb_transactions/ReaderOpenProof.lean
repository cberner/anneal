-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderOpenClient
import ReaderCountsProof
import ReaderOwnersProof

namespace MVCC.ReaderOpen

open Readers ReaderCounts

variable {M : Type}

theorem samePair (h : Header M) : arguments h = some (latest h).user := by
  change ReaderCalls.capture h = _
  exact ReaderCalls.captured _

theorem readPage (root : Root) (ok : Bool) :
    opened root ok = some (match root with | none => true | some _ => ok) := by
  cases root with
  | none => rfl
  | some _ => cases ok <;> rfl

theorem restore (r : Readers M) (p : Other) (id : Nat) :
    atKey (live r p) id compensate = some (live r p) :=
  oneKey p (fun _ _ => rfl) _ (both _).1

theorem rejected (h : Header M) (r : Readers M) (p : Other) (f : Fault) :
    early h (live r p) f = some (none, live r p) := by
  cases f with
  | header | tracker | snapshot => rfl
  | lock =>
    have attempted : attempts .lock = some 1 := rfl
    unfold early
    rw [attempted, ReaderCalls.pair]
    change (atKey (live r p) (latest h).user.id compensate).map
      (fun b => (none, b)) = _
    rw [restore]
    rfl

theorem pinned (h : Header M) (p : Other) (r : Readers M) (hr : Valid r)
    (ok : Bool) :
    beginRead h p (live r p) ok =
      finish p (latest h).user ok (live (install r (latest h).user) p) := by
  unfold beginRead
  rw [samePair, Option.bind_some, (acquired p hr (latest h).user).1, Option.bind_some]

theorem complete (h : Header M) (p : Other) (r : Readers M) (hr : Valid r)
    (ok : Bool) (good : (latest h).user.root = none ∨ ok = true) :
    Success h p r ok := by
  refine ⟨?_, Readers.opened r h, installed hr _⟩
  have page : opened (latest h).user.root ok = some true := by
    rw [readPage]
    cases good with
    | inl empty => rw [empty]
    | inr success => rw [success]; cases (latest h).user.root <;> rfl
  rw [pinned h p r hr]
  unfold finish
  rw [page]

theorem cleaned (h : Header M) (p : Other) (r : Readers M) (hr : Valid r)
    (nonempty : (latest h).user.root ≠ none) :
    beginRead h p (live r p) false = some (none, live r p) := by
  have page : opened (latest h).user.root false = some false := by
    rw [readPage]
    cases e : (latest h).user.root with
    | none => exact False.elim (nonempty e)
    | some _ => rfl
  have a := acquired p hr (latest h).user
  have release := a.2
  rw [a.1, Option.bind_some] at release
  rw [pinned h p r hr]
  unfold finish
  rw [page]
  exact congrArg (Option.map (fun b => (none, b))) release

theorem law : Law :=
  ⟨ReaderCalls.law, ReaderCounts.law, ReaderOwners.law, fun _ h p r hr =>
    ⟨rejected h r p, complete h p r hr, cleaned h p r hr⟩⟩

end MVCC.ReaderOpen
