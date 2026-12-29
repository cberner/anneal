-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditPrefix

namespace EditCheck.Witness
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Update.Machine.Caller Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type} {e : Engine σ} {a : Adapter σ τ} {h : Service σ}
  {id pc i d : Nat} {x y z : σ} {path : List (σ × σ)} {s : Regs}
  {m : Call.Method} {l : Call.Layer} {enter input : σ → Prop} {due : Bool}
  {live : WrapperInv σ} {reads : σ → σ → Regs → Data → Prop}

def Marked (e : Engine σ) (id : Nat) (live : WrapperInv σ) :=
  ∀ pc s due x, live pc s due x → Here e id pc 0 x

-- The closed clients checked each wrapper in the forward direction.
-- Any prefix used by the return rule follows exactly that check.
theorem follows (one : Determinate e a.service)
    (ok : WrapperRules e a id m l live enter reads)
    (initial : ∀ x, input x → beginAt m l live x)
    (p : Seen e a id m l input pc s due x) : live pc s due x := by
  induction p with
  | first start => exact initial _ start
  | jump _ op path step ih =>
    obtain ⟨_, _, pre, got, _, _, tail⟩ := ok.jump _ _ _ _ _ _ ih op
    cases sameEnd pre path
    rw [got] at step
    cases step
    exact tail
  | other _ op diff call path segment ih =>
    obtain ⟨_, _, _, pre, _, run, _, _, tail⟩ :=
      ok.other _ _ _ _ _ _ _ _ _ _ _ ih op diff call
    cases sameEnd pre path
    cases (samePath one run segment).1
    exact tail
  | back _ op path step exit pop ih =>
    obtain ⟨_, _, _, pre, _, got, _, _, _, _, resume⟩ :=
      ok.child _ _ _ _ _ _ _ _ ih op
    cases sameEnd pre path
    rw [got] at step
    cases step
    obtain ⟨_, returned, _, _, _, _, tail⟩ := resume _ _ _ exit
    rw [returned] at pop
    cases pop
    exact tail

theorem enters (one : Determinate e a.service)
    (ok : WrapperRules e a id m l live enter reads)
    (initial : ∀ x, input x → beginAt m l live x) :
    ∀ y, CalledFrom e a id m l input y → enter y := by
  intro y launch
  obtain ⟨_, _, _, _, _, _, _, _, p, body, path, step⟩ := launch
  obtain ⟨_, _, _, pre, _, got, _, _, _, child, _⟩ :=
    ok.child _ _ _ _ _ _ _ _ (follows one ok initial p) body
  cases sameEnd pre path
  rw [got] at step
  cases step
  exact child

theorem layerUsing (one : Determinate e a.service)
    (ok : WrapperRules e a id m l live enter reads)
    (initial : ∀ x, input x → beginAt m l live x)
    (marked : Marked e id live) : FrameRules e a id m l input reads := by
  constructor
  · intro pc s due x t j z p op path
    obtain ⟨_, y, pre, tick, depth, keep, next⟩ :=
      ok.jump _ _ _ _ _ _ (follows one ok initial p) op
    cases sameEnd pre path
    exact advances one (.tick tick) ⟨tick, depth, keep, marked _ _ _ _ next⟩
  · intro pc s due x t name args dst j v edit z p op diff call path
    obtain ⟨_, _, _, pre, sent, run, val, keep, next⟩ :=
      ok.other _ _ _ _ _ _ _ _ _ _ _ (follows one ok initial p) op diff call
    cases sameEnd pre path
    refine ⟨⟨stays one run, sent⟩, ?_⟩
    intro y log checked
    cases (samePath one run checked).1
    exact ⟨val, keep, marked _ _ _ _ next⟩
  · intro pc s due x t args dst j z p op path
    obtain ⟨due, _, _, pre, sent, tick, down, keep, head, _⟩ :=
      ok.child _ _ _ _ _ _ _ _ (follows one ok initial p) op
    cases sameEnd pre path
    exact ⟨due, sent, advances one (.tick tick) ⟨tick, down, keep, head⟩⟩
  · intro pc s x t args dst j z y last v cell p op path step exit
    obtain ⟨_, _, _, pre, _, got, _, _, _, _, resume⟩ :=
      ok.child _ _ _ _ _ _ _ _ (follows one ok initial p) op
    cases sameEnd pre path
    rw [got] at step
    cases step
    obtain ⟨_, returned, up, keep, reg, root, next⟩ := resume _ _ _ exit
    exact advances one (.tick returned)
      ⟨returned, up, keep, reg, root, marked _ _ _ _ next⟩
  · intro pc s due x t v z p op path
    obtain ⟨off, _, pre, rest⟩ := ok.close _ _ _ _ _ _ (follows one ok initial p) op
    cases sameEnd pre path
    exact ⟨off, rest⟩

theorem layer (one : Determinate e a.service)
    (ok : Wrapper e a id m l live enter)
    (initial : ∀ x, input x → beginAt m l live x)
    (marked : Marked e id live) : FrameABI e a id m l input :=
  layerUsing one ok initial marked

end EditCheck.Witness
