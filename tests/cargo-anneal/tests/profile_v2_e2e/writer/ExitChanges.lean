-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ExitClient

namespace Update.Machine.Caller.ReturnSlot
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ : Type} {id : Nat} {e : Engine σ} {r : σ → Option Out}
    {h : Handler σ} {q : Query} {out : Out}

-- A different reader result at any reachable single-frame return
-- would refute the checked invocation. Do not assume this position
-- is terminal, or require the substituted result to terminate.
def CanRead (id : Nat) (e : Engine σ) (r : σ → Option Out) (h : Handler σ)
    (q : Query) (w : Out) :=
  ∃ start z, e.boot q = .ok start ∧ Past e (serve e h) start z ∧
    ReturnsAt e id z ∧ e.depth z = 1 ∧ r z = some w

theorem stable (law : Law) (mode : Installed id e r)
    (good : AtReturn id e r h q out) :
    CanRead id e r h q out ∧ ∀ w, CanRead id e r h q w → w = out := by
  obtain ⟨start, z, boot, reached, atEnd, height, seen, tick⟩ := good
  refine ⟨⟨start, z, boot, reached, atEnd, height, seen⟩, ?_⟩
  have pre : Span e (serve e h) 0 start z := by
    clear atEnd height seen tick
    induction reached with
    | first => exact .nil
    | step _ move ih => exact ih.join (.cons move (Nat.zero_le _) .nil)
  intro w other
  obtain ⟨x, y, init, path, pos, depth, slot⟩ := other
  rw [boot] at init
  cases init
  have suffix := Execution.along one (pre.finish tick) path
  exact Option.some.inj (slot.symm.trans (law _ _ _ _ mode _ _ _ pos depth suffix).2)

def Preserves (id : Nat) (e : Engine σ) (r : σ → Option Out)
    (h : Handler σ) (q : Query) (out : Out) :=
  CanRead id e r h q out ∧
    ¬ CanRead id e r h q { out with ret := .unit } ∧
    ¬ CanRead id e r h q { out with callerMem := ⟨[]⟩ }

theorem preserves (law : Law) (mode : Installed id e r)
    (good : AtReturn id e r h q out) (pages : Memory.Pages)
    (owed : Memory.owed pages out = some none)
    (live : out.callerMem ≠ ⟨[]⟩) : Preserves id e r h q out := by
  obtain ⟨ok, eq⟩ := stable law mode good
  refine ⟨ok, ?_, ?_⟩
  · intro bad
    have wrong : Memory.owed pages { out with ret := .unit } = none := rfl
    rw [eq _ bad, owed] at wrong
    cases wrong
  intro bad
  exact live (congrArg Out.callerMem (eq _ bad).symm)

end Update.Machine.Caller.ReturnSlot
