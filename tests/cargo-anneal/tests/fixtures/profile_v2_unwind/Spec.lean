-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- If `ok` holds for the arguments, the function returns, and otherwise it
panics. Either way, it leaves the memory of the caller as it was. -/
def panicsUnless (ok : List Val → Prop) : SafeContractV2 := {
  effects := { noUnwind := false }
  postReturn := fun q out => ok q.args ∧ out.callerMem = q.callerMem
  postUnwind := fun q cm => ¬ ok q.args ∧ cm = q.callerMem
}

/-- The function never panics. These are the default effects of a contract. -/
def neverPanics : SafeContractV2 := {}

/-- The function panics only if `ok` holds. -/
def panicsOnlyIf (ok : List Val → Prop) : SafeContractV2 := {
  effects := { noUnwind := false }
  postUnwind := fun q _ => ok q.args
}

/-- `i < v.len()`, where the arguments are `v` and `i`. -/
def atOk : List Val → Prop
  | [.slicePtr _ len, .scalar i] => i.bits.toNat < len.toNat
  | _ => False

/-- `n < 8192`, where the argument is `n`. -/
def checkedOk : List Val → Prop
  | [.scalar n] => n.bits.toNat < 8192
  | _ => False

/-- `i != other && i < v.len()`, where the arguments are `v`, `i`, and
`other`. -/
def pickOk : List Val → Prop
  | [.slicePtr _ len, .scalar i, .scalar other] =>
    i.bits.toNat ≠ other.bits.toNat ∧ i.bits.toNat < len.toNat
  | _ => False

/-- Each function satisfies its contract. `checked` panics exactly if
`checkedOk` does not hold, so it does not satisfy the last two. -/
def property (p : Program) : Prop :=
  p.panicStrategy = .unwind ∧
  match Trusted.MirSemantics.getElem? p.bodies 0,
      Trusted.MirSemantics.getElem? p.bodies 1,
      Trusted.MirSemantics.getElem? p.bodies 2 with
  | some body0, some body1, some body2 =>
    BodySatisfiesSafeContractV2 p 0 body0 (panicsUnless atOk) ∧
    BodySatisfiesSafeContractV2 p 1 body1 (panicsUnless checkedOk) ∧
    BodySatisfiesSafeContractV2 p 2 body2 (panicsUnless pickOk) ∧
    ¬ BodySatisfiesSafeContractV2 p 1 body1 neverPanics ∧
    ¬ BodySatisfiesSafeContractV2 p 1 body1 (panicsOnlyIf checkedOk)
  | _, _, _ => False

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
