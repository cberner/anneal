-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import VersionedSpec
import DescentWorker
import Finisher

namespace Update.Descent.Versioned
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Public Machine.Caller

variable {σ τ : Type} {fixed : Bool} {c : Config} {k : Bytes}
    {e : Engine σ} {a : Adapter σ τ} {db : Direct.Backend τ}
    {d : Subcall} {id : Nat} {b : Direct.Instance} {init : Regs}
    {h : Payment.History τ} {pos : σ → Nat} {src : Finisher.Supply}
    {q : Schedule} {input : σ → Prop}

theorem finishWorker (ready : src.Ready fixed c q)
    (seen : Worker fixed k d e a db h pos c id b init q input (some src)) :
    Worker fixed k d e a db h pos c id b init q input := by
  refine ⟨seen.start, ?_, seen.stores, seen.exit⟩
  intro pc s es ds x t op j u tail rest z arrived step take lead
  have all := seen.advance _ _ _ _ _ _ _ _ _ _ _ _
    arrived step take lead
  intro y path segment
  obtain ⟨ok, same⟩ := all _ _ segment
  refine ⟨?_, same⟩
  cases take with
  | jump | drop | check | call => exact ok
  | finish =>
    exact Finisher.received ready (remains arrived (.head _)) ok

-- The local rules suffice with the original query, saved caller
-- memory, and history. Only the observation at finish_delete changes.
theorem finished {m : Call.Method} {before : τ} {pages : Memory.Pages}
    {reply : Handler σ} {query : Query} {reader : Option (σ → Option Out)}
    (ready : src.Ready m.fixed m.config q)
    (seen : Aligned k d e id m b init db h pos before q a pages reply query
      reader (some src)) :
    Aligned k d e id m b init db h pos before q a pages reply query reader := by
  unfold Aligned at seen ⊢
  cases boot : e.boot query with
  | error => rw [boot] at seen; exact seen
  | ok x =>
    rw [boot] at seen
    obtain ⟨start, owner, args, root, outer, inner, top, mid, worker⟩ := seen
    exact ⟨start, owner, args, root, outer, inner, top, mid, finishWorker ready worker⟩

end Update.Descent.Versioned
