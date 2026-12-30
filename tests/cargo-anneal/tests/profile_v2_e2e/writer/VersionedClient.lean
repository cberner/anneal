-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import VersionedCross
import VersionedSlice
import VersionedSegment
import TraceRun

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

variable {k : Bytes} {d : Subcall} {ws : List (Page × Option Bytes)}

def Evidence (w : EditCheck.Worker σ) (init : Regs) (k : Bytes) (d : Subcall)
    (db : Direct.Backend τ) (h : History τ) (input : σ → Prop) :=
  Client.OnRecursive w.t.c w.t.e (w.journal h) w.id w.b init w.q input
    fun z dst y path => Physical.Seen w.t.fixed w.t.c k d db h w.t.visible w.t.e
      (w.journal h).abi z y path dst

-- Specialize a checked concrete history at every transfer. Only
-- the recursive calls need additional observations of nested frames.
theorem observe (ok : w.Prepared m db { h with writes := ws })
    (suffix : ∃ later, h.writes = ws ++ later)
    (start : ∀ y, input y → Initial w init y)
    (more : Evidence w init k d db h input)
    (work : Publications.Worker w.t.e (w.journal h) db w.t.c w.id w.b init w.q input) :
    Versioned.Worker w.t.fixed k d w.t.e (w.journal h) db h w.t.visible w.t.c w.id
      w.b init w.q input := by
  refine ⟨?_, ?_, storeRules (h := { h with writes := ws }) ok start,
    fun pc s x t v root z path step lead =>
      (work.close pc s x t v root z path step lead).2.1⟩
  · intro y p
    have zero := (start y p).1
    exact ⟨zero, (w.t.account _ _ _).trans (congrArg h.state zero)⟩
  intro pc s es ds x t op j u tail rest z reached step take lead
  obtain ⟨_, run⟩ := work.advance _ _ _ _ _ _ _ _ _ _ _ _ reached step take lead
  intro y path segment
  obtain ⟨got, eq, _, _, here⟩ := run _ _ segment
  obtain ⟨span, control⟩ := crossed ok start reached step take lead segment
  simp only [Payment.covers, Bool.and_eq_true, Nat.beq_eq] at span
  obtain ⟨up, _⟩ := posts (q := w.q) (pos := w.t.visible)
    (a := w.journal h) rfl segment span.1.2
  have checked := within suffix (interval ok.checked up span.2)
  have resume : Resume w.t.e w.id j z t path op ∨ Here w.t.e w.id j 0 y := by
    cases source : w.t.source with
    | installed => exact .inl (control source).1
    | observed => exact .inr here
  refine ⟨?_, span.1.1, eq, fun _ _ => ⟨w.t.account _ _ _, w.t.account _ _ _⟩, resume⟩
  cases take with
  | jump | check | drop | finish => exact ⟨got, span.1.2, checked⟩
  | @call id xs dst j v es ds =>
    cases yes : recursive id with
    | true =>
      rw [Observed, yes]
      exact ⟨got.1, more _ _ _ _ _ _ _ _ _ _ _ _ _ _ reached step yes lead segment⟩
    | false =>
      simp only [Observed, yes, Bool.false_eq_true, ite_false]
      cases site : Nat.beq id Site.newRoot with
      | true =>
        refine ⟨got.1, ?_, span.1.2, checked⟩
        cases source : w.t.source with
        | installed => exact .inl ((control source).2 site)
        | observed => exact .inr got.2
      | false => exact ⟨got, span.1.2, checked⟩

theorem witnessed (ok : w.Prepared m db { h with writes := ws })
    (suffix : ∃ later, h.writes = ws ++ later) (checked : w.check m init)
    (extra : ∀ x, w.t.e.boot w.t.q = .ok x →
      Evidence w init k d db h (CalledFrom w.t.e (w.journal h) m.outer.target m m.inner
        (CalledFrom w.t.e (w.journal h) w.t.id m m.outer (fun y => y = x)))) :
    Aligned k d w.t.e w.t.id m w.b init db h w.t.visible (h.state 0) w.q
      (w.adapter h) w.t.pages w.t.f w.t.q := by
  obtain ⟨_, _, seen⟩ := (EditCheck.Worker.verified.2 _ _ _ _ _ _ _ ok checked).1
  have worker := Publications.forget seen
  unfold Publications.Aligned at worker
  unfold Aligned
  cases boot : w.t.e.boot w.t.q with
  | error _ => rw [boot] at worker; exact worker
  | ok x =>
    rw [boot] at worker
    obtain ⟨state, owner, args, root, outer, inner, work⟩ := worker
    refine ⟨state, owner, args, root, ?_⟩
    unfold Local
    dsimp only
    rw [ok.config, ok.fixed] at outer inner work ⊢
    obtain ⟨outerLinks, innerLinks, top, mid, active⟩ := launch (h := h) ok.target checked boot
    refine ⟨WrapperStore.keptAt outerLinks outer, WrapperStore.keptAt innerLinks inner,
      top, mid, ?_⟩
    rw [ok.target] at work ⊢
    exact observe ok suffix active (extra x boot) work

-- Package the uniform observation before specializing the engine.
-- Reducing Aligned at a concrete query unfolds the entire boot path.
structure Recorded (k : Bytes) (e : Engine σ) (id : Nat) (m : Call.Method)
    (b : Direct.Instance) (init : Regs) (db : Direct.Backend τ)
    (h : History τ) (pos : σ → Nat) (before : τ) (q : Schedule)
    (a : Adapter σ τ) (pages : Memory.Pages) (reply : Handler σ) (query : Query)
    (reader : Option (σ → Option Out) := none) : Prop where
  aligned : ∀ d, Aligned k d e id m b init db h pos before q a pages reply query reader

theorem through (ok : w.Prepared m db { h with writes := ws })
    (suffix : ∃ later, h.writes = ws ++ later) (checked : w.check m init)
    (none : w.q.events.filterMap Descent.selected = []) :
    Recorded k w.t.e w.t.id m w.b init db h w.t.visible (h.state 0) w.q
      (w.adapter h) w.t.pages w.t.f w.t.q := by
  constructor
  intro d
  apply witnessed ok suffix checked
  intro x boot pc s f xs v es ds y t dst j z target path reached _ test _ _
  have mem := member (remains reached (List.Mem.head _)) test
  rw [none] at mem
  cases mem

theorem ready (ok : w.Prepared m db h) (checked : w.check m init)
    (none : w.q.events.filterMap Descent.selected = []) :
    Recorded k w.t.e w.t.id m w.b init db h w.t.visible (h.state 0) w.q
      (w.adapter h) w.t.pages w.t.f w.t.q :=
  through (ws := h.writes) ok ⟨[], (List.append_nil _).symm⟩ checked none

-- The scheduled descent is the same one that returned into the
-- observed destination. Use its own blocks and publication versions.
theorem checkedAt {z y : σ} {path : List (σ × σ)} {dst : Nat}
    (ok : w.Prepared m db h) (checked : w.check m init)
    (found : Client.locate w m init = some (z, dst))
    (ran : w.t.trail (w.t.e.depth z) w.fuel z = some (y, path))
    (native : Physical.Seen w.t.fixed w.t.c k d db h w.t.visible w.t.e
      (w.journal h).abi z y path dst) :
    h.Valid db ∧ Aligned k d w.t.e w.t.id m w.b init db h w.t.visible (h.state 0)
      w.q (w.adapter h) w.t.pages w.t.f w.t.q := by
  refine ⟨ok.physical, witnessed (ws := h.writes) ok
    ⟨[], (List.append_nil _).symm⟩ checked ?_⟩
  intro x boot
  exact Client.covers (w := w) (start := z) (slot := dst)
    rfl (Client.locatedAt rfl found boot) ⟨y, path, ran, native⟩

end Update.Descent.Versioned
