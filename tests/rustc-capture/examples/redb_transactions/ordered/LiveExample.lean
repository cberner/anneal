-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LiveSnapshot

namespace MVCC.LiveExample
open Isolation PublicMap LiveDriver LiveSnapshot
open GuardOps (State)
open RangeLog (blank)

def Retained (f : File) (x : State) (s : ServiceOps.State) (c : RangeLog.Ledger)
    (h : Handle) (y : State) (t : ServiceOps.State) (xs : List Item) :=
  Keeps f x s blank xs y t c h x.current.user ∧ Replay f x.acquire s xs y t blank c

def Published (f : File) (x : State) (s : ServiceOps.State) :=
  ∃ xs y t c h,
    Retained f x s c h y t xs ∧
    (∃ before source a,
      Item.mk before source (.deferred a (.register .done)) y t ∈ xs) ∧
    y.now = 1 ∧ y.db.invalid = false ∧ h.kind = .table ∧
    Ask f x y t h c (.point [1]) (.point (some [])) ∧
    Ask f x y t h c (.point [2]) (.point none) ∧
    Ask f x y t h c (.scan .unbounded .unbounded false) (.rows [([1], []), ([3], [42])]) ∧
    Ask f x y t h c (.scan .unbounded .unbounded true) (.rows [([3], [42]), ([1], [])])

-- A surviving iterator yields two independent value owners after
-- cancellation. The tracker release belongs to the last value drop.
def Aborted (f : File) (x : State) (s : ServiceOps.State) :=
  ∃ xs y t c h,
    Retained f x s c h y t xs ∧
    (∃ before source a r after target,
      Item.mk before source (.cancel a r) after target ∈ xs) ∧
    y.now = 0 ∧ h.kind = .value ∧ GuardOps.references y 0 = some 1 ∧
    ∃ g stack z d,
      let last := Item.mk y t (.release 0 g h (some stack)) z t
      Run f x.acquire s (xs ++ [last]) z t blank d ∧
      Checked f last ∧ ReleaseLive.Freed stack 0 0 ∧ GuardOps.references z 0 = none

def Law :=
  ∃ f x s, Ready f x s ∧ x.db.readers.next = 0 ∧ x.now = 0 ∧
    x.current.user.data = [([1], []), ([3], [42])] ∧
    (∃ failed, Run f x s [⟨x, s, .acquire failed (.build false), x, s⟩] x s blank blank ∧
      ReadService.Returns x failed (.build false)) ∧
    (∃ stack, ReadService.Returns x stack (.build true)) ∧
    CanRead f x s blank ∧ Published f x s ∧ Aborted f x s

end MVCC.LiveExample
