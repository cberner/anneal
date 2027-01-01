-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Panic
public import Anneal.AutoV2.Step

public section

/-!
# A panic does not return (`Anneal.EquivV2.Lost`)

`ReplacesV2` promises nothing for an input on which the original panics. A
comparison may therefore stop at a panic of the original, once it is clear that
no cleanup block turns the panic into a normal return. `AutoV2.unwindOk` decides
which unwind actions are clear.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The execution faulted, or ended without a returned value. -/
structure Lost (r : StepResult State TerminalOut) : Prop where
  step : ∀ s, r ≠ .step s
  returned : ∀ out, r ≠ .done (.returned out)

theorem Lost.fault (k : FaultKind) : Lost (.fault k) :=
  ⟨fun _ h => (by injection h), fun _ h => (by injection h)⟩

theorem Lost.aborted (cm : CallerMemory) : Lost (.done (.aborted cm)) :=
  ⟨fun _ h => (by injection h), fun _ h => (by injection h with h; injection h)⟩

theorem Lost.unwound (cm : CallerMemory) : Lost (.done (.unwound cm)) :=
  ⟨fun _ h => (by injection h), fun _ h => (by injection h with h; injection h)⟩

/-- A frame waits at a call from which a panic does not enter a cleanup
block. -/
@[expose] def LeavesOnPanic (p : Program) (c : FrameState) : Prop :=
  ∃ body bb callee args dst t uw, activeFrameBody p c = some body ∧
    Trusted.MirSemantics.getElem? body.basicBlocks c.blockIdx = some bb ∧
    bb.terminator = .call callee args dst t uw ∧
    AutoV2.unwindOk p.panicStrategy uw = true

theorem attach_lost {callers : List FrameState}
    {r : StepResult State TerminalOut} (h : Lost r) :
    Lost (attachCallers callers r) := by
  cases callers with
  | nil => exact h
  | cons c cs =>
    cases r with
    | step s => exact absurd rfl (h.step s)
    | fault k => exact .fault k
    | done o =>
      cases o with
      | returned out => exact absurd rfl (h.returned out)
      | aborted cm => exact .aborted cm
      | unwound cm => exact .unwound cm

theorem single_lost {ps : PanicStrategy} {uw : UnwindAction}
    (h : AutoV2.unwindOk ps uw = true) (body : Body) (frame : FrameState)
    (m : MemoryState) (cm : CallerMemory) (b : Bool) :
    Lost (evalSingleFrameUnwindPanicV2 body frame m cm ps uw b) := by
  unfold evalSingleFrameUnwindPanicV2
  cases b with
  | true => exact .fault _
  | false =>
    cases ps with
    | abort =>
      cases uw with
      | cleanup t => injection h
      | _ => exact .aborted _
    | unwind =>
      cases uw with
      | cleanup t => injection h
      | unreachable => injection h
      | terminate => exact .aborted _
      | continue_ =>
        change Lost (match deallocateFrameLocalsV2 m frame.locals with
          | .error k => .fault k
          | .ok mem1 =>
            .done (.unwound (extractReturnMemoryV2 cm mem1 [])))
        cases deallocateFrameLocalsV2 m frame.locals with
        | error k => exact .fault k
        | ok m1 => exact .unwound _

theorem propagate_lost {p : Program} (cm : CallerMemory) :
    ∀ {cs : List FrameState}, (∀ c, c ∈ cs → LeavesOnPanic p c) →
      ∀ m, Lost (propagateUnwindV2 p m cm cs)
  | [], _, _ => .unwound _
  | c :: cs, h, m => by
    exact match h c (.head _) with
    | ⟨body, bb, callee, args, dst, t, uw, h1, h2, h3, h4⟩ => by
      dsimp only [propagateUnwindV2]
      rw [h1]
      dsimp only
      rw [h2]
      dsimp only
      cases !Nat.beq c.stmtIdx bb.statements.length with
      | true => exact .fault _
      | false =>
        rw [h3]
        cases uw with
        | cleanup t => injection h4
        | unreachable => exact .fault _
        | terminate =>
          change Lost (if p.hasLocalPanicHandler then _ else _)
          cases p.hasLocalPanicHandler with
          | true => exact .fault _
          | false => exact .aborted _
        | continue_ =>
          change Lost (match deallocateFrameLocalsV2 m c.locals with
            | .error k => .fault k
            | .ok mem2 => propagateUnwindV2 p mem2 cm cs)
          cases deallocateFrameLocalsV2 m c.locals with
          | error k => exact .fault k
          | ok m2 =>
            exact propagate_lost cm (fun c' hc => h c' (.tail _ hc)) m2

/-- A panic does not return if no frame has a cleanup block for it. -/
theorem panic_lost {p : Program} {uw : UnwindAction}
    (h : AutoV2.unwindOk p.panicStrategy uw = true) (body : Body)
    (frame : FrameState) {callers : List FrameState}
    (hC : ∀ c, c ∈ callers → LeavesOnPanic p c) (m : MemoryState)
    (cm : CallerMemory) :
    Lost (AutoV2.afterPanic p body frame callers m cm uw) := by
  have hOne := single_lost h body frame m cm p.hasLocalPanicHandler
  unfold AutoV2.afterPanic
  cases callers with
  | nil => exact hOne
  | cons c cs =>
    dsimp only
    cases uw with
    | continue_ =>
      cases hps : p.panicStrategy with
      | abort => rw [hps] at hOne; exact attach_lost hOne
      | unwind =>
        change Lost (evalUnwindPanicV2 p body frame (c :: cs) m cm .continue_)
        unfold evalUnwindPanicV2
        cases p.hasLocalPanicHandler with
        | true => exact .fault _
        | false =>
          rw [hps]
          change Lost (match deallocateFrameLocalsV2 m frame.locals with
            | .error k => .fault k
            | .ok mem1 => propagateUnwindV2 p mem1 cm (c :: cs))
          cases deallocateFrameLocalsV2 m frame.locals with
          | error k => exact .fault k
          | ok m1 => exact propagate_lost cm hC m1
    | _ => exact attach_lost hOne

end Anneal.EquivV2
