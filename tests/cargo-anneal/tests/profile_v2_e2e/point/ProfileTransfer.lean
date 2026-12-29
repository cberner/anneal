-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProfileSpec
import Init.Data.List.Lemmas

namespace Dispatch
open Trusted.MirAst

private theorem project (b : Body) (pc : Nat) (s : Regs) :
    step b pc s = (observe b).blocks[pc]?.bind (fun k => k s) := by
  simp only [step, observe, List.getElem?_map]
  cases b.basicBlocks[pc]? <;> rfl

private theorem follow {b d : Body} (eq : ∀ pc s, step b pc s = step d pc s)
    {post stop pc s calls} (p : Path b post stop pc s calls) :
    Path d post stop pc s calls := by
  induction p with
  | jump atPc _ ih => exact .jump ((eq _ _).symm.trans atPc) ih
  | check atPc h _ ih => exact .check ((eq _ _).symm.trans atPc) h ih
  | yes atPc h _ ih => exact .yes ((eq _ _).symm.trans atPc) h ih
  | no atPc h _ ih => exact .no ((eq _ _).symm.trans atPc) h ih
  | call atPc _ ih => exact .call ((eq _ _).symm.trans atPc) ih
  | copy atPc h _ ih => exact .copy ((eq _ _).symm.trans atPc) h ih
  | cursors atPc _ ih => exact .cursors ((eq _ _).symm.trans atPc) ih
  | mapped atPc _ ih => exact .mapped ((eq _ _).symm.trans atPc) ih
  | sum atPc _ ih => exact .sum ((eq _ _).symm.trans atPc) ih
  | index atPc h _ ih => exact .index ((eq _ _).symm.trans atPc) h ih
  | last atPc h _ ih => exact .last ((eq _ _).symm.trans atPc) h ih
  | windows atPc _ ih => exact .windows ((eq _ _).symm.trans atPc) ih
  | more atPc h _ ih => exact .more ((eq _ _).symm.trans atPc) h ih
  | stop atPc h _ ih => exact .stop ((eq _ _).symm.trans atPc) h ih
  | trim live _ ih => exact .trim live ih
  | done atPc h => exact .done ((eq _ _).symm.trans atPc) h
  | cut h => exact .cut h
  | compared xs v atPc h _ ih =>
    exact .compared xs v ((eq _ _).symm.trans atPc) h ih

theorem agree {xs ys : List Body} (same : xs.map observe = ys.map observe) :
    Agree xs ys := by
  constructor
  · simpa only [List.length_map] using congrArg List.length same
  intro i b d left right
  have atI := congrArg (fun vs => vs[i]?) same
  simp only [List.getElem?_map, left, right, Option.map_some, Option.some.injEq] at atI
  have eq : ∀ pc s, step b pc s = step d pc s := by
    intro pc s
    rw [project b, project d, atI]
  exact ⟨congrArg Projection.name atI, congrArg Projection.arity atI,
    congrArg Projection.external atI, eq, fun _ _ _ =>
      ⟨follow eq, follow (fun pc s => (eq pc s).symm)⟩⟩

end Dispatch
