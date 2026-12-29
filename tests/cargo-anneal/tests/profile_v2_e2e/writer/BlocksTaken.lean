-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BlocksWalk
import FrameRun

namespace Update.Descent.Blocks
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

variable {b : Body} {slot : Option Data} {exit : Option Nat}
    {pc : Nat} {s : Regs} {inputs : List Frame.Input} {rest : List Nat}

-- The concrete trace still visits every block. Retain only the live
-- registers while elaborating a long suffix, then restore the others.
theorem Walk.extended {visits : List Nat} {t : Regs}
    (h : Frame.Extends s t) (path : Walk b slot exit visits pc s inputs) :
    Walk b slot exit visits pc t inputs := by
  induction path generalizing t with
  | done block ret work value same stop =>
    obtain ⟨u, eq, ext⟩ := h.block _ work
    exact .done block ret eq (ext 0 value) same stop
  | @more pc _ _ _ a q step ok _ ih =>
    obtain ⟨r, eq, pcEq, ext, allowed⟩ := h.move b pc a step
    refine .more eq (allowed ok) ?_
    rw [← pcEq]
    exact ih ext

theorem Walk.trim (live : List Nat)
    (path : Walk b slot exit rest pc (keep s live) inputs) :
    Walk b slot exit rest pc s inputs :=
  extended (Frame.Extends.trim s live) path

theorem Walk.yes {t cond i j} (seen : step b pc s = some (t, .choice cond i j))
    (h : cond) (next : Walk b slot exit rest i t inputs) :
    Walk b slot exit (pc :: rest) pc s inputs := by
  refine .more (a := .branch true) (q := ⟨i, t, cond⟩) ?_ h next
  rw [Frame.next, seen]
  rfl

theorem Walk.no {t cond i j} (seen : step b pc s = some (t, .choice cond i j))
    (h : ¬cond) (next : Walk b slot exit rest j t inputs) :
    Walk b slot exit (pc :: rest) pc s inputs := by
  refine .more (a := .branch false) (q := ⟨j, t, ¬cond⟩) ?_ h next
  rw [Frame.next, seen]
  rfl

theorem Walk.borrow {q}
    (seen : Frame.next b pc s (.supply Frame.borrow) = some q)
    (valid : q.guard) (next : Walk b slot exit rest q.pc q.regs inputs) :
    Walk b slot exit (pc :: rest) pc s (Frame.borrow :: inputs) :=
  .more (a := .supply Frame.borrow) seen valid next

theorem Walk.skip {id args bb t ops dst k}
    (block : b.basicBlocks[pc]? = some bb)
    (ran : statements s bb.statements = some t)
    (endAt : bb.terminator = .callVia .boolThen id ops ⟨dst, []⟩ (some k) .unreachable)
    (valid : operands t ops = some [boolean false, .fields args])
    (next : Walk b slot exit rest k (put t dst (some absent)) inputs) :
    Walk b slot exit (pc :: rest) pc s (.skip id args :: inputs) := by
  refine .more (a := .supply (.skip id args)) (q :=
    ⟨k, put t dst (some absent), id = id ∧
      operands t ops = some [boolean false, .fields args]⟩) ?_ ⟨rfl, valid⟩ next
  rw [Frame.next, Frame.resume, block]
  dsimp only [bind, Option.bind]
  rw [ran]
  dsimp only [bind, Option.bind]
  rw [endAt, Frame.respond]

end Update.Descent.Blocks
