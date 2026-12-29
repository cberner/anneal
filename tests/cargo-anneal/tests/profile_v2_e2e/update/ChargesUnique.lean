-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ChargesSpec
import PublishCharge

namespace Update.Descent.Charges
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
variable {fixed : Bool} {c : Config} {k : Bytes} {d : Subcall}
    {ys : List Data} {bills : List (List Request)}


private theorem ins {ctx ps other} (h : Insert ctx ps ys bills)
    (alt : Insert ctx ps ys other) : other = bills := by
  induction h generalizing other with
  | leaf one =>
    cases alt with
    | leaf two => cases Option.some.inj (one.symm.trans two); rfl
  | branch _ lower first ih =>
    cases alt with
    | branch tail child second =>
      cases Option.some.inj (lower.symm.trans child)
      cases Option.some.inj (first.symm.trans second)
      cases ih tail
      rfl

private theorem cut {g route other} (h : Erase fixed c k g route ys bills)
    (alt : Erase fixed c k g route ys other) : other = bills := by
  induction h generalizing other with
  | tip _ first =>
    cases alt with
    | tip _ second => cases Option.some.inj (first.symm.trans second); rfl
  | branch _ first _ _ ih =>
    cases alt with
    | branch tail second _ _ =>
      cases (Publish.Trail.deterministic first second).2
      cases ih tail
      rfl

theorem unique {other} (h : Each fixed c k ys bills d)
    (alt : Each fixed c k ys other d) : other = bills := by
  cases d with
  | idle => cases h
  | put => exact ins h.2 alt.2
  | miss => exact alt.2.trans h.2.symm
  | cut => exact cut h alt

end Update.Descent.Charges
