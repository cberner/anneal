-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ChargesOrder

namespace Update.Descent.Charges
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
variable {fixed : Bool} {c : Config} {k : Bytes} {d : Subcall}
    {ys : List Data} {bills : List (List Request)}


theorem billsForInsert {ctx ps rs}
    (wrote : Publish.writes ctx ps ys = some rs) :
    ∃ bills, Insert ctx ps ys bills ∧ total bills = rs := by
  induction ctx generalizing ps ys rs with
  | nil => cases wrote
  | cons z ctx ih =>
    cases ps with
    | nil => cases z <;> cases ctx <;> cases wrote
    | cons p ps =>
      cases ys with
      | nil => cases z <;> cases ctx <;> cases ps <;> cases wrote
      | cons y ys =>
        cases z with
        | leaf t bs =>
          cases ctx with
          | cons => cases wrote
          | nil =>
            cases ps with
            | cons => cases wrote
            | nil =>
              cases ys with
              | cons => cases wrote
              | nil => exact ⟨[rs], .leaf wrote, later⟩
        | branch l bs =>
          rw [Publish.writes] at wrote
          generalize value : ys.head? = child at wrote
          cases child with
          | none => cases wrote
          | some x =>
            generalize down : Publish.writes ctx ps ys = batch at wrote
            cases batch with
            | none => cases wrote
            | some lower =>
              simp only [Option.bind_eq_bind, Option.bind_some] at wrote
              generalize up : Publish.branchWrites l bs p.start x = parent at wrote
              cases parent with
              | none => cases wrote
              | some bill =>
                obtain ⟨tail, read, link⟩ := ih down
                have eq : lower ++ bill = rs := Option.some.inj wrote
                exact ⟨bill :: tail, .branch read value up,
                  later.trans ((congrArg (· ++ bill) link).trans eq)⟩

end Update.Descent.Charges
