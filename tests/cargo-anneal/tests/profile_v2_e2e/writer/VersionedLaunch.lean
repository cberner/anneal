-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditProof
import ForwardFrame
import VersionedSpec
import WrapperStore

namespace Update.Descent.Versioned
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Public Machine.Caller
open Machine.Payment (History ordered charges)
open Machine.Publications (Arrived Complete writes)
open Physical (Matches)

variable {σ τ : Type}

open EditCheck

variable {w : EditCheck.Worker σ} {m : Call.Method} {init : Regs}
    {db : Direct.Backend τ} {h : History τ} {x : σ} {input : σ → Prop}

def Initial (w : EditCheck.Worker σ) (init : Regs) (x : σ) :=
  w.t.visible x = 0 ∧ w.Blocks ⟨0, init, w.q.events, w.q.drops, x⟩

-- Instantiate the checked path again with the counter itself as
-- the state. This works for stores that repeat an earlier image.
theorem onFrames {t : Case σ} {id : Nat} {l : Call.Layer} {enter : σ → Prop}
    {store : Nat → τ} {publish : σ × σ → List Request}
    {reads projected : σ → σ → Regs → Data → Prop}
    (seen : WrapperRules t.e (t.viewWith store publish) id m l
      (PathWith t id m l enter reads) enter projected)
    (starts : ∀ x, input x → beginAt m l (PathWith t id m l enter reads) x)
    (hold : ∀ x z u v, reads x z u v → t.visible z = t.visible x) :
    FrameClock t.e (t.viewWith store publish) id m l
      (Seen t.e (t.viewWith store publish) id m l input) t.visible := by
  refine FrameClock.restrict (live := PathWith t id m l enter reads) ?_
    (fun _ _ _ _ p => Witness.follows EditCheck.one seen starts p)
  have check : WrapperRules t.e (t.viewWith (fun i => i) publish) id m l
      (PathWith t id m l enter reads) enter (fun x z _ _ => t.visible z = t.visible x) :=
    wrapperUsing _ _ hold
  constructor
  · intro pc s due x u j z y live step lead tick
    obtain ⟨_, _, pre, got, _, keep, _⟩ := check.jump _ _ _ _ _ _ live step
    cases Witness.sameEnd pre lead
    rw [got] at tick
    cases tick
    rwa [t.account, t.account] at keep
  · intro pc s due x u name args dst j v edit z y path live step other call lead run
    obtain ⟨_, _, _, pre, _, seg, _, keep, _⟩ :=
      check.other _ _ _ _ _ _ _ _ _ _ _ live step other call
    cases Witness.sameEnd pre lead
    cases (Witness.samePath EditCheck.one seg run).1
    rwa [t.account, t.account] at keep
  · intro pc s x u args dst j z y live step lead tick
    obtain ⟨_, _, _, pre, _, got, _, keep, _⟩ := check.child _ _ _ _ _ _ _ _ live step
    cases Witness.sameEnd pre lead
    rw [got] at tick
    cases tick
    rwa [t.account, t.account] at keep
  · intro pc s x u args dst j z y last v cell w live step lead tick exit pop
    obtain ⟨_, _, _, pre, _, got, _, _, _, _, resume⟩ :=
      check.child _ _ _ _ _ _ _ _ live step
    cases Witness.sameEnd pre lead
    rw [got] at tick
    cases tick
    obtain ⟨_, returned, _, keep, _⟩ := resume _ _ _ exit
    rw [returned] at pop
    cases pop
    rwa [t.account, t.account] at keep
  · intro pc s x u v z live step lead
    obtain ⟨_, _, pre, _, keep⟩ := check.close _ _ _ _ _ _ live step
    cases Witness.sameEnd pre lead
    exact keep

-- An observed path supplies its successor from the next checked
-- block. Use the transfer evidence for every installed path.
private theorem control {t : Case σ} {b : Bool} {p : Prop}
    (seen : t.control b = true) (endpoint : p) : b = true ∨ p := by
  cases source : t.source with
  | observed => exact .inr endpoint
  | installed => exact .inl (Case.checked seen source)

theorem markedPath {t : Case σ} {id l enter reads} :
    Witness.Marked t.e id (PathWith t id m l enter reads) := by
  intro _ _ _ _ path
  cases path with
  | jump pre | other pre | child pre | done pre => exact Witness.head pre

-- Read the same registers at the same continuations as the
-- checked path. Determinism fixes the block end and passive span.
theorem onLinks {t : Case σ} {id : Nat} {l : Call.Layer} {enter : σ → Prop}
    {store : Nat → τ} {publish : σ × σ → List Request}
    {reads projected : σ → σ → Regs → Data → Prop}
    (seen : WrapperRules t.e (t.viewWith store publish) id m l
      (PathWith t id m l enter reads) enter projected)
    (starts : ∀ x, input x → beginAt m l (PathWith t id m l enter reads) x) :
    WrapperStore.Linked t.e (t.viewWith store publish) id m l input := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro pc s due x u j z y live step lead tick
    cases Witness.follows EditCheck.one seen starts live with
    | jump pre op got depth _ rest keep switch =>
      rw [op] at step
      cases step
      cases Witness.sameEnd pre lead
      rw [got] at tick
      cases tick
      exact ⟨control switch ⟨depth, markedPath _ _ _ _ rest⟩, keep⟩
    | other _ op | child _ op | done _ op => rw [op] at step; cases step
  · intro pc s due x u name args dst j v edit z y path live step other call lead run
    cases Witness.follows EditCheck.one seen starts live with
    | jump _ op | done _ op => rw [op] at step; cases step
    | child _ op =>
      rw [op] at step
      cases step
      exact False.elim (other rfl)
    | other pre op _ result _ seg _ _ rest keep link =>
      rw [op] at step
      cases step
      rw [result] at call
      cases call
      cases Witness.sameEnd pre lead
      obtain ⟨rfl, rfl⟩ := Witness.samePath EditCheck.one seg run
      exact ⟨control link (markedPath _ _ _ _ rest), keep⟩
  · intro pc s x u args dst j z y last v cell live step lead tick exited
    cases Witness.follows EditCheck.one seen starts live with
    | jump _ op => rw [op] at step; cases step
    | other _ op ne =>
      rw [op] at step
      cases step
      exact False.elim (ne rfl)
    | child pre op _ push _ _ _ exit pop depth _ _ _ _ rest _ saved =>
      rw [op] at step
      cases step
      cases Witness.sameEnd pre lead
      rw [push] at tick
      cases tick
      obtain ⟨rfl, rfl, rfl⟩ := Reply.agrees exit exited
      apply control saved
      constructor
      · intro _ terminal
        rw [pop] at terminal
        cases terminal
      · intro w next
        rw [pop] at next
        cases next
        exact ⟨depth, markedPath _ _ _ _ rest⟩
  · intro pc s x u args dst j z live step lead
    cases Witness.follows EditCheck.one seen starts live with
    | jump _ op => rw [op] at step; cases step
    | other _ op ne =>
      rw [op] at step
      cases step
      exact False.elim (ne rfl)
    | child _ op _ _ _ _ _ _ _ _ _ _ _ _ _ dest =>
      rw [op] at step
      cases step
      exact dest
  · intro pc s x u v z live step lead
    cases Witness.follows EditCheck.one seen starts live with
    | jump _ op | other _ op => rw [op] at step; cases step
    | done _ _ _ _ last => exact last

def StartedAt (w : EditCheck.Worker σ) (m : Call.Method) (init : Regs)
    (h : History τ) (x : σ) :=
  let e := w.t.e
  let a := w.journal h
  let outer := Seen e a w.t.id m m.outer (fun z => z = x)
  let inner := CalledFrom e a w.t.id m m.outer (fun z => z = x)
  WrapperStore.Linked e a w.t.id m m.outer (fun z => z = x) ∧
    WrapperStore.Linked e a m.outer.target m m.inner inner ∧
    FrameClock e a w.t.id m m.outer outer w.t.visible ∧
    FrameClock e a m.outer.target m m.inner (Seen e a m.outer.target m m.inner inner)
      w.t.visible ∧
    ∀ y, CalledFrom e a m.outer.target m m.inner inner y → Initial w init y

-- Both wrappers must lead to a worker with no earlier publications.
private theorem through {r} (target : m.inner.target = w.id)
    (checked : w.visit m init x = some r) :
    StartedAt w m init h x := by
  let inner := LayerPath w.t m.outer.target m m.inner (Initial w init)
  let outer := LayerPath w.t w.t.id m m.outer (beginAt m m.inner inner)
  have call : r.exits w.t w.t.id x ∧ beginAt m m.outer outer x := by
    apply wrapped _ checked
    intro y a child
    apply wrapped _ child
    intro z reply worker
    split at worker
    · rename_i before
      obtain ⟨exit, run⟩ := EditCheck.Worker.walked worker
      rw [target]
      exact ⟨exit, Nat.beq_eq.mp before, run⟩
    · cases worker
  have first := wrapperWith (t := w.t) (m := m) (l := m.outer)
    (id := w.t.id) (enter := beginAt m m.inner inner) h.state (charges w.q w.t.visible)
  have second := wrapperWith (t := w.t) (m := m) (l := m.inner)
    (id := m.outer.target) (enter := Initial w init) h.state (charges w.q w.t.visible)
  have start : ∀ y, y = x → beginAt m m.outer outer y :=
    fun _ eq => eq.symm ▸ call.2
  have child := Witness.enters EditCheck.one first start
  exact ⟨onLinks first start, onLinks second child,
    onFrames first start (fun _ _ _ _ got => got.2.2.2),
    onFrames second child (fun _ _ _ _ got => got.2.2.2),
    Witness.enters EditCheck.one second child⟩

theorem launch (target : m.inner.target = w.id)
    (checked : w.check m init) (boot : w.t.e.boot w.t.q = .ok x) :
    StartedAt w m init h x := by
  unfold EditCheck.Worker.check at checked
  split at checked
  · rename_i y vs start args
    rw [boot] at start
    cases start
    have seen := (Bool.and_eq_true _ _ |>.mp checked).2
    unfold EditCheck.Worker.returned at seen
    split at seen
    · rename_i r called
      exact through target called
    · cases seen
  · cases checked

end Update.Descent.Versioned
