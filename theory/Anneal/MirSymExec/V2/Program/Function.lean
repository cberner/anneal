-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirSymExec.V2.Program.Checked

public section

/-!
# Verifying a function once for entry and for calls

A specification maps a query to its exact result. A missing result rejects
the proof, even when the argument types are correct. Introduce the argument
values in MIR order using `ForArgs`, then execute one symbolic segment
using `prove_segment`. The same proof supplies both the public entry claim
and a contract usable under any suspended caller with restored memory.
-/

namespace Anneal.MirSymExec.V2.ProgramExec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

@[expose] def ForArgs (ts : List MirTy) (goal : List Val → Prop) : Prop :=
  ∀ vs, checkArgsMatchV2 vs ts = true → goal vs

namespace ForArgs

theorem cons {t : MirTy} {ts : List MirTy} {goal : List Val → Prop}
    (step : ∀ v, checkValV2 v t = true → ForArgs ts (fun vs => goal (v :: vs))) :
    ForArgs (t :: ts) goal := by
  intro vs h
  let ⟨v, rest, eq, hv, hs⟩ := checkArgsMatchV2_cons_iff.mp h
  rw [eq]
  exact step v hv rest hs

theorem uint {w : IntWidth} {ts : List MirTy} {goal : List Val → Prop}
    (step : ∀ x : BitVec 128, x.toNat < intWidthModulus w →
      ForArgs ts (fun vs => goal (unsigned w x :: vs))) :
    ForArgs (.int w false :: ts) goal := by
  apply cons
  intro v h
  let ⟨x, eq, hx⟩ := unsigned_inv h
  rw [eq]
  exact step x hx

theorem option {t : MirTy} {ts : List MirTy} {goal : List Val → Prop}
    (step : ∀ o, checkValV2 (.optionVal o) (.option t) = true →
      ForArgs ts (fun vs => goal (.optionVal o :: vs))) :
    ForArgs (.option t :: ts) goal := by
  apply cons
  intro v h
  let ⟨o, eq, ho⟩ := option_inv h
  rw [eq]
  exact step o ho

theorem nil {goal : List Val → Prop} (h : goal []) : ForArgs [] goal := by
  intro vs hs
  rw [checkArgsMatchV2_nil_iff.mp hs]
  exact h

end ForArgs

structure VerifiedFn (p : Program) (id : DefId) (b : Body)
    (model : Query → Option TerminalOut) : Prop where
  entry : Establishes p id b model
  call : ∀ {i : DefId} {cm : CallerMemory} {m : MemoryState} {vs : List Val}
    {out : TerminalOut}, Restored cm m →
    PlainArgs m ((b.locals.drop 1).take b.argumentCount) vs →
    model ⟨vs, cm⟩ = some out → Contract (entryProgForBody p i) id b cm m vs out

theorem verify_function {p : Program} {id : DefId} {b : Body}
    {model : Query → Option TerminalOut}
    (hb : Trusted.MirSemantics.getElem? p.bodies id = some b)
    (hadm : BodyStaticAdmittedV2 p b = true)
    (hinit : PlainEntry p id b)
    (proof : ∀ (i : DefId) (cm : CallerMemory) (m : MemoryState), Restored cm m →
      ForArgs ((b.locals.drop 1).take b.argumentCount) (fun vs =>
        ∃ out, model ⟨vs, cm⟩ = some out ∧
          Contract (entryProgForBody p i) id b cm m vs out)) :
    VerifiedFn p id b model := by
  constructor
  · apply by_contract hb hadm hinit
    intro q hq
    exact proof id _ _ (restored_entry hq.1) q.args hq.2.1
  · intro i cm m vs out hm ha he
    let ⟨_, actual, run⟩ := proof i cm m hm vs ha.types
    rw [he] at actual
    cases actual
    exact run

theorem prove_segment {p : Program} {id : DefId} {b : Body}
    {cm : CallerMemory} {m : MemoryState} {vs : List Val}
    {spec : Option TerminalOut} {out : TerminalOut}
    (fuel : Nat) (stop : State → Bool) (eq : spec = some out)
    (h : ∀ link post, Accepts p link post out →
      (segment p stop fuel (enter link id b cm m vs)).Holds (Continues p post)) :
    ∃ result, spec = some result ∧ Contract p id b cm m vs result :=
  ⟨out, eq, fun link post k => segment_sound (h link post k)⟩

/-- A checked unsigned sum has the same result as the unbounded sum on
success. Use that form of the model even for a nested call. -/
theorem VerifiedFn.sum {p : Program} {id : DefId} {b : Body}
    {model : Query → Option TerminalOut} (f : VerifiedFn p id b model)
    {i : DefId} {cm : CallerMemory} {m : MemoryState} {vs : List Val}
    {n : Nat} {w : IntWidth} (hm : Restored cm m)
    (ha : PlainArgs m ((b.locals.drop 1).take b.argumentCount) vs)
    (eq : model ⟨vs, cm⟩ = some (if n < intWidthModulus w then
      .returned ⟨unsigned w (BitVec.ofNat 128 n), cm⟩ else .aborted cm)) :
    Contract (entryProgForBody p i) id b cm m vs (checkedSum w cm n) :=
  f.call hm ha (by rw [checkedSum_eq]; exact eq)

end Anneal.MirSymExec.V2.ProgramExec
