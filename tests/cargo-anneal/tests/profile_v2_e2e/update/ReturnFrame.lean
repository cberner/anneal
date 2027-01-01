-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnSteps

namespace Update.Machine.Caller
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type} {e : Engine σ} {h : Service σ} {start x y z : σ}
    {id pc i d : Nat} {a : Adapter σ τ} {out : Out} {m : Call.Method} {l : Call.Layer} {input : σ → Prop}

-- Pair the reached block with the prefix used in the local clauses.
-- Its existence follows by following this one execution forward.
def active (e : Engine σ) (a : Adapter σ τ) (start : σ) (id : Nat)
    (m : Call.Method) (l : Call.Layer) (input : σ → Prop) : WrapperInv σ :=
  fun pc s due x =>
    Seen e a id m l input pc s due x ∧ Current e a.service start id pc x

def nested (e : Engine σ) (a : Adapter σ τ) (start : σ) (id : Nat)
    (m : Call.Method) (l : Call.Layer) (input : σ → Prop) (y : σ) :=
  CalledFrom e a id m l input y ∧ Current e a.service start l.target 0 y

theorem wrap {helper : σ → Prop} (w : Guide e a.service start helper)
    (side : SideCalls e a.service start helper id l)
    (abi : FrameABI e a id m l input)
    {enter : σ → Prop} (lower : ∀ y, nested e a start id m l input y → enter y) :
    Wrapper e a id m l (active e a start id m l input) enter := by
  constructor
  · intro pc s due x t j live step
    obtain ⟨z, pre, reached, pos⟩ := w.leading live.2
    obtain ⟨y, move, tick, depth, keep, head⟩ :=
      w.next reached (abi.jump _ _ _ _ _ _ _ live.1 step pre)
    exact ⟨z, y, pre, tick, depth, keep, .jump live.1 step pre tick,
      .step reached move, depth.symm ▸ pos, head⟩
  · intro pc s due x t name args dst j v edit live step other call
    obtain ⟨z, pre, reached, pos⟩ := w.leading live.2
    obtain ⟨⟨act, sent⟩, all⟩ :=
      abi.other _ _ _ _ _ _ _ _ _ _ _ _ live.1 step other call pre
    obtain ⟨y, path, run⟩ := w.segment reached pos act
      (side _ _ _ _ _ _ _ _ _ step other pre reached)
    obtain ⟨reg, keep, head⟩ := all _ _ run
    have cross := run.reach
    exact ⟨z, y, path, pre, sent, run, reg, keep,
      .other live.1 step other call pre run, reached.follow cross.1,
      cross.2.symm ▸ pos, head⟩
  · intro pc s due x t args dst j live step
    obtain ⟨z, pre, reached, pos⟩ := w.leading live.2
    obtain ⟨rfl, sent, action⟩ := abi.child _ _ _ _ _ _ _ _ _ live.1 step pre
    obtain ⟨y, move, tick, down, keep, head⟩ := w.next reached action
    have joined := reached.step move
    have child : 0 < e.depth y := down.symm ▸ Nat.zero_lt_succ _
    refine ⟨rfl, z, y, pre, sent, tick, down, keep, head,
      lower y ⟨⟨pc, s, x, t, args, dst, j, z, live.1, step, pre, tick⟩,
        joined, child, head⟩, ?_⟩
    intro last v cell exit
    have atEnd := joined.follow exit.1
    obtain ⟨u, edge, pop, up, paid, reg, root, nextPC⟩ :=
      w.next atEnd (abi.back _ _ _ _ _ _ _ _ _ _ _ _ live.1 step pre tick exit)
    have same := Nat.succ.inj (up.symm.trans down)
    exact ⟨u, pop, up, paid, reg, root, .back live.1 step pre tick exit pop,
      atEnd.step edge, same.symm ▸ pos, nextPC⟩
  · intro pc s due x t v live step
    obtain ⟨z, pre, _, _⟩ := w.leading live.2
    obtain ⟨off, rest⟩ := abi.close _ _ _ _ _ _ _ live.1 step pre
    exact ⟨off, z, pre, rest⟩

end Update.Machine.Caller
