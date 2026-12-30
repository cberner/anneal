-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OpenImage

namespace MVCC.ReaderExample
open GuardOps ReaderLive

-- Fail on a real page read after acquiring the guard. Check both
-- release branches on the same snapshot, with and without a second
-- owner of that id. Neither failure leaves a new registration.
def Cancelled (f : PublicMap.File) (x : State) (s : ServiceOps.State) (last : Bool) :=
  ∃ i : OpenImage.Sample, ∃ stack frames release,
    OpenImage.Started x i (.build false) ∧
    OpenImage.Returned f x s i (.build false) stack ∧
    i.nested = .build frames ∧ frames.cleanup = some release ∧
    (release.locks.view.read release.locks.input.after).unlocked = last ∧
    (release.entry.view.read release.entry.input.after).removed = last ∧
    (attempt x (.build false)).2 = x ∧
    execute x (.build false) = some (none, references x)

def Law :=
  ∃ f x s, LiveDriver.Ready f x s ∧ x.current.user.root.isSome = true ∧
    references x x.now = none ∧ Cancelled f x s true ∧
    ∃ i : OpenImage.Sample, ∃ stack,
      OpenImage.Started x i (.build true) ∧ OpenImage.Returned f x s i (.build true) stack ∧
      LiveDriver.Ready f x.acquire s ∧ references x.acquire x.now = some 1 ∧
      Cancelled f x.acquire s false

end MVCC.ReaderExample
