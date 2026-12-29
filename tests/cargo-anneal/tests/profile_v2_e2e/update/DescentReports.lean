-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DescentEvents
import FrameUnique

namespace Update.Descent
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}

-- With the same service inputs each frame has just one answer.
-- Use agreement at every level, including frames that return
-- equal data but consumed different action sequences.
theorem answers {ps : List Frame.Code} {xs ys : List Data}
    (p : Frame.Reports ps xs) (q : Frame.Reports ps ys) : xs = ys := by
  induction ps generalizing xs ys with
  | nil =>
    cases xs with
    | cons => cases p
    | nil =>
      cases ys with
      | cons => cases q
      | nil => rfl
  | cons _ _ ih =>
    cases xs with
    | nil => cases p
    | cons x xs =>
      cases ys with
      | nil => cases q
      | cons y ys =>
        obtain ⟨⟨_, l, r⟩, rest⟩ := p
        obtain ⟨⟨_, m, s⟩, more⟩ := q
        rw [Frame.unique r s (l.trans m.symm), ih rest more]

end Update.Descent
