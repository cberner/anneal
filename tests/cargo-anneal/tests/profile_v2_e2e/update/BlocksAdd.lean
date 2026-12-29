-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BlocksRuleSpec

namespace Update.Descent.Blocks
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

variable {σ τ : Type}

variable {ctx : List Publish.Context} {ps es : List Frame.Code}
    {ys : List Data} {bills : List (List Request)}

-- Derive all of the applied programs from the projected replay.
-- In particular each call to a parent receives its child's reply,
-- with no assumption on what the native slot will contain.
theorem insert (ok : Charges.Insert ctx ps ys bills)
    (nested : Frame.Nested es ys) :
    Prepared (adds ctx ps es) ys bills := by
  induction ok generalizing es with
  | @leaf t bs p y rs issued =>
    cases es with
    | nil => cases nested
    | cons e es =>
      obtain ⟨rest, code, recv, run⟩ := nested
      cases es with
      | nil =>
        exact .cons (charge := fun _ => Publish.leafWrites t bs p.start)
          .nil ⟨recv, rfl⟩ run issued
      | cons => cases rest
  | @branch l bs ctx p ps y ys rs bills child _ atHead issued ih =>
    cases es with
    | nil => cases nested
    | cons e es =>
      obtain ⟨rest, code, recv, run⟩ := nested
      refine .cons (charge := fun _ =>
        ys.head?.bind (Publish.branchWrites l bs p.start))
        (ih rest) ⟨recv, rfl⟩ run ?_
      rw [atHead]
      exact issued

end Update.Descent.Blocks
