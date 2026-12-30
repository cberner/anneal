-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ControllerPath
import TypedSteps
import ReaderFrames

namespace MVCC.TypedPath
open MirView TypedCalls
open ControllerPath (Machine Visit Run Models Walk Returned action trace erase decisions)

-- The service supplies the concrete invocation. It need not produce
-- symbolic locals, a vector of decisions, an instruction-level frame
-- proof for the whole invocation, or a bound on its running time.
structure Input (M : Type) where
  machine : Machine M
  holds : Flow.Env → M → Prop
  before : M
  blocks : List Visit
  after : M

variable {M : Type}

structure Admitted (b : Body) (x : Input M) : Prop where
  model : Models x.machine x.holds
  start : x.holds .input x.before
  run : Run b x.machine (some 0) x.before x.blocks x.after

def Input.op (x : Input M) := action x.machine x.holds

structure Checked (b : Body) (p : Flow.Body) (x : Input M) (t : Call) : Prop where
  used : Uses b (decisions x.blocks) t
  raw : Returned b x.machine x.holds x.before x.blocks x.after t.log t.state
  complete : ∃ n, At b t n ∧ projected p n (.next 0 .input (decisions x.blocks) id) =
    .done t.events t.state
  -- Apply a service result to this actual invocation, using the
  -- same record and initial state as the call-site calculation.
  result : ∀ (S : Type) (read : M → S) (act : Service S) y,
    Frame x.op read act → ReaderFrames.Completed t act (read x.before) y →
      act (read x.after) (.returned (t.state 0)) = some y
  effect : ∀ (S : Type) (read : M → S) test (act : Service S) (post : S → Prop),
    Frame x.op read (listen test act) → TypedCalls.Effect t test act (read x.before) post →
      post (read x.after)

def Deterministic (m : Machine M) :=
  ∀ pc op x y z, m.perform pc op x y → m.perform pc op x z → y = z

def Unique (b : Body) (x : Input M) :=
  ∀ vs y, Run b x.machine (some 0) x.before vs y → vs = x.blocks ∧ y = x.after

def Law :=
  ∀ b name p, Matches b name p → ∀ (M : Type) (x : Input M), Admitted b x →
    (∃ t, Checked b p x t) ∧
    (∀ t, Uses b (decisions x.blocks) t → Checked b p x t) ∧
    (Deterministic x.machine → Unique b x)

end MVCC.TypedPath
