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


theorem billsForDelete {g route rs}
    (ran : Publish.charged fixed c k g route ys rs) :
    ∃ bills, Erase fixed c k g route ys bills ∧ total bills = rs := by
  induction route generalizing ys rs with
  | tip =>
    obtain ⟨path, cut⟩ := ran
    refine ⟨[[], [], rs], .tip path cut, ?_⟩
    rw [later, later, later, List.append_nil, List.append_nil]
    rfl
  | branch _ _ _ ih =>
    cases ys with
    | nil => cases ran
    | cons x xs =>
      cases xs with
      | nil => cases ran
      | cons y tail =>
        obtain ⟨lower, done, answer, bill, charges, repaired, pass, rfl⟩ := ran
        obtain ⟨bills, paid, link⟩ := ih done
        refine ⟨[] :: bill :: bills, .branch paid charges repaired pass, ?_⟩
        rw [later, later, List.append_nil, link]

end Update.Descent.Charges
