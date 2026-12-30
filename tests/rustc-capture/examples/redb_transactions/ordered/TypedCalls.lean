-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ControllerRun

namespace MVCC.TypedCalls
open MirView

-- A call record carries no proposed branch sequence. Read each
-- non-constant switch from the transfer that actually consumed it.
structure Call where
  log : Trail
  state : Flow.Env

def choices : Trail → List Nat → List Nat
  | .start, tail => tail
  | .snoc log _ _ (.transfer (.switch ..) (some k)), tail => choices log (k :: tail)
  | .snoc log _ _ _, tail => choices log tail

def Call.path (t : Call) := choices t.log []
def Call.events (t : Call) := observe t.log [.returned (t.state 0)]
def Call.exit (t : Call) := State.returned t.log t.state

-- A chunk uses the controller's existing fuel limit. Resume at the
-- exact pending block with all locals, choices and history intact.
-- A normal return is stable under additional chunks. Neither a cut
-- nor an unfinished loop can be submitted as a return.
def native (b : Body) : Nat → State → State
  | 0, s => s
  | n + 1, s => native b n (run b none s)

def projected (p : Flow.Body) : Nat → Flow.Step → Flow.Step
  | 0, s => s
  | n + 1, s => projected p n (Flow.run p none s)

def At (b : Body) (t : Call) (n : Nat) :=
  native b n (entry 0 t.path) = t.exit

def Accepted (b : Body) (t : Call) := ∃ n, At b t n

-- The controller proofs of a specific bounded path also give a
-- replay certificate for that path with the very same branches.
def Uses (b : Body) (ds : List Nat) (t : Call) :=
  Accepted b t ∧ t.path = ds

-- Select only the events visible to a particular service. Storage
-- lifetimes, other controllers' calls and the return leave its
-- projection unchanged. Verify that fact in the per-primitive frame.
def listen {S : Type} (test : Flow.Event → Bool) (act : Service S) : Service S :=
  fun s e => if test e then act s e else some s

def Effect {S : Type} (t : Call) (test : Flow.Event → Bool)
    (act : Service S) (initial : S) (result : S → Prop) :=
  ∀ (Mem : Type) (op : Primitive Mem) (read : Mem → S),
    Frame op read (listen test act) →
    ∀ before after, read before = initial → Applies op before t.log after → result (read after)

def Law :=
  ∀ b name p, Matches b name p →
    (∀ n state, view (native b n state) = projected p n (view state)) ∧
    (∀ n ds (t : Call), native b n (entry 0 ds) = t.exit → t.path = ds ∧ At b t n) ∧
    (∀ ds events, Flow.trace p ds = some events ↔
      ∃ t, Uses b ds t ∧ t.events = events ∧ At b t 1) ∧
    (∀ ds events t, Flow.trace p ds = some events → Uses b ds t → t.events = events) ∧
    ∀ n t, At b t n →
      projected p n (.next 0 .input t.path id) = .done t.events t.state ∧
      ∀ (S : Type) (test : Flow.Event → Bool) (act : Service S) (s y : S),
        (∀ value, test (.returned value) = false) →
        fold act s (t.events.filter test) = some y → Effect t test act s (fun z => z = y)

end MVCC.TypedCalls
