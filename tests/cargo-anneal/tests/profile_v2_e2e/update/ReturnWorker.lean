-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnFrame
import ReturnDepth
import CallerEntry

namespace Update.Machine.Caller
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type} {e : Engine σ} {h : Service σ} {start x y z : σ}
    {id pc i d : Nat} {a : Adapter σ τ} {out : Out} {m : Call.Method} {input : σ → Prop}
    {db : Direct.Backend τ} {c : Config} {b : Direct.Instance}
    {init : Regs} {q : Schedule} {before : τ} {post : τ → Result → Prop}

def working (e : Engine σ) (a : Adapter σ τ) (start : σ) (c : Config)
    (id : Nat) (b : Direct.Instance) (init : Regs) (q : Schedule)
    (input : σ → Prop) : WorkerInv σ :=
  fun pc s es ds rs x =>
    Spent e a c id b init q input pc s es ds rs x ∧
      Current e a.service start id pc x

theorem work {helper : σ → Prop} (w : Guide e a.service start helper)
    (side : ∀ pc y z, Lead e id pc 0 y z → Past e a.service start z → helper z)
    (abi : WorkerABI e a db c id b init q input) :
    Controller e a db c id b q (working e a start c id b init q input) := by
  constructor
  · intro pc s es ds rs x t op j u tail rest live step take
    obtain ⟨z, pre, reached, pos⟩ := w.leading live.2
    obtain ⟨act, all⟩ :=
      abi.advance _ _ _ _ _ _ _ _ _ _ _ _ _ live.1 step take pre
    obtain ⟨y, path, run⟩ := w.segment reached pos act (side _ _ _ pre reached)
    obtain ⟨received, paid, head⟩ := all _ _ run
    have cross := run.reach
    exact ⟨z, y, path, _, pre, run, received, paid,
      .step live.1 step take pre run, reached.follow cross.1, cross.2.symm ▸ pos, head⟩
  · intro pc s rs x t v root live step
    obtain ⟨z, pre, _, _⟩ := w.leading live.2
    exact ⟨z, pre, abi.close _ _ _ _ _ _ _ _ live.1 step pre⟩

theorem derive (w : Execution e a.service start out)
    (here : Current e a.service start id 0 start)
    (localABI : Local e a db id m b init q start) :
    Started m init b q e a id db start := by
  obtain ⟨outer, inner, worker⟩ := localABI
  have r := w.route id m
  refine ⟨_, _, _, ?_, wrap r.steps r.outer outer ?_, wrap r.steps r.inner inner ?_,
    work r.steps r.worker worker⟩
  · exact ⟨.first rfl, here⟩
  · exact fun _ h => ⟨.first h.1, h.2⟩
  · exact fun _ h => ⟨.first h.1, h.2⟩

theorem fromReturn (rooted : Rooted e id) (steps : Statements e)
    (bounds : Stack.Sound e) (cert : Certified e id m b init db before q post) :
    FromReturn e id m b init db before q post := by
  have rule := depthLaw steps bounds
  refine ⟨rule, ?_⟩
  intro a pages reply query ok n out done
  have both : heights e reply query n = true ∧
      Prepared e id m b init db before q a pages reply query := by
    unfold Aligned at ok
    unfold Prepared
    unfold invoke at done
    unfold heights
    cases boot : e.boot query with
    | error _ => rw [boot] at done; cases done
    | ok x =>
      rw [boot] at ok done
      obtain ⟨measured, shape⟩ := rule reply n x out done
      obtain ⟨state, owner, args, header, localABI⟩ := ok
      obtain ⟨depth, atEntry⟩ := rooted query x boot
      have pos : 0 < e.depth x := depth.symm ▸ Nat.zero_lt_one
      exact ⟨measured, state, owner, args, header,
        derive (out := out) ⟨shape, fun h => Execution.along one (sound done) h⟩
          ⟨.first, pos, atEntry⟩ localABI⟩
  obtain ⟨depth, ready⟩ := both
  obtain ⟨v, _, _, unique, rest⟩ := cert.2 _ _ _ _ ready
  cases unique n out done
  exact ⟨depth, ready, unique, rest⟩

end Update.Machine.Caller
