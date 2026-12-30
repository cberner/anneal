-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicationsClient
import VersionedLaunch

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

open EditCheck.Witness (current sameEnd samePath)
open EditCheck.Worker (live controller transferOk)

private theorem atBlock (ok : w.Prepared m db h)
    (start : ∀ y, input y → Initial w init y)
    {pc s es ds}
    (arrived : Arrived w.t.e (w.journal h) w.t.c w.id w.b init w.q
      input pc s es ds x) :
    w.Blocks ⟨pc, s, es, ds, x⟩ := by
  have begins : ∀ y, input y → w.live 0 init w.q.events w.q.drops w.q.requests y := by
    intro y first
    obtain ⟨before, run⟩ := start y first
    refine ⟨?_, run⟩
    rw [Payment.pending, before, List.drop_zero]
  obtain ⟨_, pathTo⟩ := Publications.prefixOf arrived
  obtain ⟨_, checked⟩ := current EditCheck.one (controller ok) begins pathTo
  exact checked

theorem storeRules (ok : w.Prepared m db h)
    (start : ∀ y, input y → Initial w init y) :
    StoreFlow.Rules w.t.e (w.journal h) w.t.c w.id w.b init w.q input := by
  constructor
  · intro y first
    have checked := atBlock ok start (.first first)
    cases checked with
    | more _ _ _ _ _ init => exact init rfl
    | stop _ _ _ _ _ _ _ _ _ last => exact False.elim (last rfl)
  · intro pc s es ds x t op j u tail rest z y path arrived step take lead segment
    have checked := atBlock ok start arrived
    cases checked with
    | more pre acted move _ _ _ stored =>
      rw [acted] at step
      cases step
      cases sameEnd pre lead
      obtain ⟨run, all⟩ := transferOk move
      obtain ⟨rfl, rfl⟩ := samePath EditCheck.one run segment
      obtain ⟨rfl, rfl, rfl, rfl, _⟩ := all _ _ _ _ take
      exact stored
    | stop _ acted =>
      rw [acted] at step
      cases step
      cases take

-- Preserve the callee inputs and return copy checked on this very
-- trail. The versioned theorem reconstructs the constructor reply.
def HeaderAt (w : EditCheck.Worker σ) (y : σ) (path : List (σ × σ)) :
    Direct.Transfer → Prop
  | .call id xs dst _ => Nat.beq id Site.newRoot = true →
    Machine.Header.observed w.t.e w.t.view.abi xs dst y path = true
  | _ => True

private theorem captured {z t es ds op a path} (source : w.t.source = .installed)
    (h : w.transfer z t es ds op = some (a, path)) :
    HeaderAt w a.state path op := by
  cases op with
  | call =>
    simp only [EditCheck.Worker.transfer] at h
    split at h
    · split at h
      · rename_i ok
        cases h
        simp only [Bool.and_eq_true] at ok
        intro site
        have checked := Case.checked ok.1.2 source
        rw [site] at checked
        exact checked
      · cases h
    · cases h
  | _ => exact True.intro

theorem crossed (ok : w.Prepared m db h)
    (start : ∀ y, input y → Initial w init y)
    {pc s es ds z y path t op j u tail rest}
    (arrived : Arrived w.t.e (w.journal h) w.t.c w.id w.b init w.q
      input pc s es ds x)
    (step : Direct.step w.b.code pc s = some (t, op))
    (take : Take w.t.c w.q.effect t op es ds j u tail rest)
    (lead : Lead w.t.e w.id pc 0 x z)
    (segment : Segment w.t.e (w.journal h).service (w.t.e.depth z) z y path) :
    Payment.covers w.q w.t.visible op x z y path ∧
      (w.t.source = .installed →
        Resume w.t.e w.id j z t path op ∧ HeaderAt w y path op) := by
  have checked := atBlock ok start arrived
  cases checked with
  | more pre acted move covered next =>
    rw [acted] at step
    cases step
    cases sameEnd pre lead
    obtain ⟨run, _⟩ := transferOk move
    obtain ⟨rfl, rfl⟩ := samePath EditCheck.one run segment
    refine ⟨covered, fun source => ⟨?_, captured source move⟩⟩
    cases take with
    | jump | check => exact Case.checked (EditCheck.Worker.atLocal move).1 source
    | call | finish | drop => exact EditCheck.Worker.handed source move
  | stop _ acted =>
    rw [acted] at step
    cases step
    cases take

end Update.Descent.Versioned
