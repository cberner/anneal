-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ForwardWorker

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type} {e : Engine σ} {a : Adapter σ τ}
    {db : Direct.Backend τ} {m : Call.Method} {l : Call.Layer}
    {id pc : Nat} {s : Regs} {x y z : σ} {rs : List Request}
    {pos : σ → Nat} {post : Nat → τ → Prop} {live : WrapperInv σ} {enter : σ → Prop}

-- The lower frame cannot be skipped or applied twice. Its returned
-- root and register zero are read before popping that frame, and its
-- whole payment transfers to the caller unchanged.
def Invoked (e : Engine σ) (a : Adapter σ τ) (db : Direct.Backend τ)
    (m : Call.Method) (id : Nat) (enter : σ → Prop) (v cell : Data)
    (rs : List Request) (pos : σ → Nat) (post : Nat → τ → Prop) :=
  ∀ x, enter x → ∃ z, AtExit e a id x z v (some cell) ∧
    Direct.Run db m.config (a.state x) rs (a.state z) ∧
      pos x = 0 ∧ post (pos z) (a.state z)

theorem FrameClock.restrict {small : WrapperInv σ}
    (h : FrameClock e a id m l live pos)
    (lift : ∀ pc s due x, small pc s due x → live pc s due x) :
    FrameClock e a id m l small pos where
  jump start := h.jump (lift _ _ _ _ start)
  other start := h.other (lift _ _ _ _ start)
  child start := h.child (lift _ _ _ _ start)
  back start := h.back (lift _ _ _ _ start)
  close start := h.close (lift _ _ _ _ start)

theorem FrameClock.constant :
    FrameClock e a id m l live (fun _ => 0) := by
  constructor <;> intros <;> rfl

private theorem passiveCall {name args v edit value root}
    (apart : name ≠ l.target)
    (sent : Bindings.call ⟨m.fixed, m.config, l.target, value, root⟩
      name args = some (v, edit)) :
    (passive m l).call name args = some (v, edit) := by
  have diff : Nat.beq name l.target = false := by
    cases h : Nat.beq name l.target with
    | false => rfl
    | true => exact False.elim (apart (Nat.eq_of_beq_eq_true h))
  simp only [passive, Bindings.call, diff, Bool.false_eq_true, ↓reduceIte] at sent ⊢
  exact sent

private theorem nested {head child endAt : σ} {value cell}
    (pre : Lead e id pc 0 x head)
    (step : e.tick head = .step child)
    (down : e.depth child = e.depth head + 1)
    (h : AtExit e a l.target child endAt value (some cell))
    (result : e.tick endAt = .step y)
    (up : e.depth child = e.depth y + 1) :
    Span e a.service (e.depth x) x y ∧ e.depth y = e.depth x := by
  have leading := pre.reach a.service
  rw [leading.2] at down
  have restored := (Nat.succ.inj (up.symm.trans down))
  have deep : e.depth x ≤ e.depth child := by
    rw [down]
    exact Nat.le_succ _
  exact ⟨leading.1.join (.cons (.tick step) deep
    ((h.1.lower deep).join (.cons (.tick result) (Nat.le_of_eq restored.symm) .nil))),
    restored⟩

private theorem same {due : Bool}
    (pre : Span e a.service (e.depth x) x y) (dep : e.depth y = e.depth x)
    (view : a.state y = a.state x) (kept : pos y = pos x) {v cell}
    (last : ∃ z, AtExit e a id y z v cell ∧
      Direct.Run db m.config (a.state y) (if due then rs else []) (a.state z) ∧
      (if due then pos y = 0 ∧ post (pos z) (a.state z) else pos z = pos y)) :
    ∃ z, AtExit e a id x z v cell ∧
      Direct.Run db m.config (a.state x) (if due then rs else []) (a.state z) ∧
      (if due then pos x = 0 ∧ post (pos z) (a.state z) else pos z = pos x) := by
  obtain ⟨z, done, paid⟩ := last
  rw [view, kept] at paid
  exact ⟨z, done.prepend pre dep, paid⟩

theorem idle {c u v} (h : Direct.Run db c u [] v) : v = u := by
  cases h
  rfl

theorem Wrapper.run {es owner value cell v after due}
    (rules : Wrapper e a id m l live enter)
    (clock : FrameClock e a id m l live pos)
    (lower : Invoked e a db m l.target enter value cell rs pos post)
    (walk : Walk l.body ⟨m.fixed, m.config, l.target, value, cell⟩
      pc s es v owner after)
    (start : live pc s due x) :
    ∃ z, AtExit e a id x z v after ∧
      Direct.Run db m.config (a.state x) (if due then rs else []) (a.state z) ∧
      (if due then pos x = 0 ∧ post (pos z) (a.state z) else pos z = pos x) := by
  induction walk generalizing due x with
  | jump step _ ih =>
    obtain ⟨_, _, pre, tick, dep, view, awake⟩ :=
      rules.jump _ _ _ _ _ _ start step
    have reached := pre.reach a.service
    have eq := dep.trans reached.2
    exact same (reached.1.join (.cons (.tick tick) (Nat.le_of_eq eq.symm) .nil))
      eq view (clock.jump start step pre tick) (ih awake)
  | @call _ _ _ name args dst j answer edit _ _ _ _ step sent _ ih =>
    by_cases target : name = l.target
    · subst name
      simp only [Bindings.call, Nat.beq_refl, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at sent
      obtain ⟨rfl, rfl⟩ := sent
      obtain ⟨rfl, head, child, pre, _, tick, down, view, _, here, resume⟩ :=
        rules.child _ _ _ _ _ _ _ _ start step
      obtain ⟨endAt, exit, paid, zero, holds⟩ := lower child here
      obtain ⟨y, ret, up, linked, _, _, awake⟩ := resume _ _ _ exit
      obtain ⟨preludeRun, dep⟩ := nested pre tick down exit ret up
      obtain ⟨z, last, nothing, finalCount⟩ := ih awake
      have unchanged : a.state z = a.state y := idle nothing
      have popped := clock.back start step pre tick exit ret
      have sameCount : pos z = pos endAt := Eq.trans finalCount popped
      rw [view] at paid
      refine ⟨z, last.prepend preludeRun dep, ?_⟩
      rw [unchanged, linked, sameCount]
      exact ⟨paid, (clock.child start step pre tick).symm.trans zero, holds⟩
    · obtain ⟨_, _, _, pre, _, run, _, view, awake⟩ :=
        rules.other _ _ _ _ _ _ _ _ _ _ _ start step target (passiveCall target sent)
      obtain ⟨span, dep⟩ := pre.cross run
      exact same span dep view
        (clock.other start step target (passiveCall target sent) pre run) (ih awake)
  | done step =>
    obtain ⟨rfl, z, pre, stop, ok, view, value, cell⟩ :=
      rules.close _ _ _ _ _ _ start step
    obtain ⟨span, dep⟩ := pre.reach a.service
    refine ⟨z, ⟨span, dep, stop, ok, value, cell⟩, ?_⟩
    rw [view]
    exact ⟨.nil _, clock.close start step pre⟩

end Update.Machine
