-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativeRun

namespace MirView

-- Each complete path used by a controller has a typed execution, with
-- no cut, no unused decisions and the same return origin. This is the
-- reverse of Matches.execution. A path of a *slice* is allowed to end
-- at an internal block and is covered by Matches.one and Matches.all.
def Returns (b : Body) (ds : List Nat) (events : List Flow.Event) :=
  ∃ log env, run b none (entry 0 ds) = .returned log env ∧
    events = observe log [.returned (env 0)]

def Complete :=
  ∀ b name p, Matches b name p →
    ∀ ds events, Flow.trace p ds = some events ↔ Returns b ds events

def slice (b : Body) (first last : Nat) (ds : List Nat) :=
  resume b (some last) (entry first ds)

def turn (b : Body) (pc : Nat) (ds : List Nat) :=
  resume b (some pc) (step b none pc .input ds .start)

-- Back edges keep the caller's locals. The correspondence covers the
-- first step (even a switch at the loop head), then the entire lap.
def Pieces :=
  ∀ b name p, Matches b name p →
    (∀ first last ds, slice b first last ds = Flow.slice p first last ds) ∧
    ∀ head ds, turn b head ds = Flow.turn p head ds

end MirView
