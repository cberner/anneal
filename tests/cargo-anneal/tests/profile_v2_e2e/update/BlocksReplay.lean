-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BlocksAdd
import BlocksCut
import BlocksObserve
import ChargesPaid

namespace Update.Descent.Blocks
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

variable {σ τ : Type}

variable {fixed : Bool} {c : Config} {k : Bytes} {q : Schedule} {d : Subcall}

theorem compile {ys bills} (session : Charges.Each fixed c k ys bills d) :
    Prepared (rules fixed c k d) ys bills := by
  cases d with
  | idle => cases session
  | put => exact insert session.2 session.1
  | miss =>
    obtain ⟨path, rfl⟩ := session
    exact missing path
  | cut => exact removed session

-- The model supplies the witness for every rule. Local checks on
-- a never-issued rule alone would have given no such guarantee.
theorem replay (calls : Explains fixed c k q d) : Law fixed c k q d := by
  refine ⟨fun _ _ session => compile session, ?_⟩
  intro σ τ e a path dst y id args out event recurse h
  obtain ⟨_, ⟨ys, ran⟩, _⟩ := calls id args out event recurse
  obtain ⟨bills, issued, _, _⟩ := Charges.checked.1 ys _ ran
  obtain ⟨ids, delivered, payments, endAt, aligned⟩ := h
  obtain ⟨linked, head, rfl⟩ := (compile issued).seen aligned
  exact ⟨ys, payments, recorded ids linked, delivered.trans head, endAt, issued⟩

end Update.Descent.Blocks
