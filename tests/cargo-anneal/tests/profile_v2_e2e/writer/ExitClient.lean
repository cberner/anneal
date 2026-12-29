-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ExitFrame
import WrapperStore
import VersionedReturn

namespace Update.Machine.Caller.ReturnSlot
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type} {e : Engine σ} {a : Adapter σ τ} {reader : σ → Option Out}
    {id : Nat} {m : Call.Method} {pages : Memory.Pages} {query : Query}
    {start : σ} {k : Bytes} {d : Descent.Subcall} {b : Direct.Instance} {init : Regs}
    {db : Direct.Backend τ} {h : Payment.History τ} {pos : σ → Nat}
    {before : τ} {q : Schedule} {reply : Handler σ}

-- Specialize the rule to an independently checked frame. In this
-- direction even the concrete caller's success is unnecessary.
private theorem concrete {writes : List PageLog.Request} (law : Law) (installed : Installed id e reader)
    (code : ReturnBlocks.Wrapper e id m m.outer)
    (level : e.depth start = 1)
    (kept : WrapperStore.Kept e (Memory.view e id m.config m.fixed a pages query writes)
      id m m.outer (fun y => y = start)) :
    WrapperStore.Read e (Memory.view e id m.config m.fixed a pages query writes)
      id m (fun y => y = start) reader := by
  have rules := WrapperStore.Kept.complete kept code
  obtain ⟨links, obs⟩ := kept
  refine ⟨links, obs.jump, obs.other, obs.child, obs.back, ?_⟩
  intro pc s due x t v z seen act lead
  have prior := (prefixAt rules seen).2.trans level
  have depth := (lead.reach a.service).2.trans prior
  have atEnd := (code.close act lead).1
  obtain ⟨valid, keep, val, cell⟩ :=
    obs.close _ _ _ _ _ _ _ seen act lead
  have finish : Machine.Complete e (Memory.view e id m.config m.fixed a pages query writes) id :=
    Memory.finalStep
  obtain ⟨o, tick, held, data, header⟩ := finish z depth atEnd valid
  have read := (law id σ e reader installed a.service z o atEnd depth (.stop tick)).2
  change (if Nat.beq (e.depth z) 1 then
    Memory.first e id z = false ∧ ∃ w, e.tick z = .done (.returned w)
    else a.validExit z) at valid
  rw [depth, Nat.beq_refl, ite_eq_left rfl] at valid
  refine ⟨valid.1, ?_⟩
  intro w eq
  cases Option.some.inj (eq.symm.trans read)
  exact ⟨held.trans keep, data.trans val, header.trans cell⟩

theorem observed (law : Law) (installed : Installed id e reader)
    (code : ReturnBlocks.Wrapper e id m m.outer)
    (ok : Descent.Versioned.Aligned k d e id m b init db h pos before q
      a pages reply query) :
    Descent.Versioned.Aligned k d e id m b init db h pos before q
      a pages reply query (some reader) := by
  have origin : Rooted e id := by
    cases installed with
    | ordinary => exact initialSeq
    | borrows => exact initialTb
  unfold Descent.Versioned.Aligned at ok ⊢
  cases boot : e.boot query with
  | error _ => rw [boot] at ok; exact ok
  | ok x =>
    rw [boot] at ok
    obtain ⟨state, owner, args, root, outer, inner, work⟩ := ok
    exact ⟨state, owner, args, root,
      concrete law installed code (origin _ _ boot).1 outer, inner, work⟩

end Update.Machine.Caller.ReturnSlot
