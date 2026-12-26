-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbQueries

@[expose] public section

namespace QueryRun

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.MirWp.Queries

/-!
Run the ordinary interpreter or the checked transition for one
read-only service. Every successful execution carries evidence of
all its transitions, including the universal result of the call.
-/

structure Service where
  name : String
  layout : StructLayout
  answer : Query → Val

abbrev Service.stub (a : Service) := observation a.name a.layout a.answer

noncomputable def inputOK (b : Body) (q : Query) :
    Decidable (ValidEntryArgsTb b q) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  dsimp only
  cases h : tyListHasDynV2 ((b.locals.drop 1).take b.argumentCount) <;> exact inferInstance

noncomputable def outputOK (b : Body) (v : Val) (m : CallerMemory) :
    Decidable (ValidMirReturnValTb b v m) := by
  unfold ValidMirReturnValTb ValidMirReturnValTbWith
  cases h : Trusted.MirSemantics.getElem? b.locals 0 <;> exact inferInstance

theorem selected {a : Service} {b : Body}
    (name : stringBeq b.identity a.stub.identity = true)
    (ty : bodyMatchesMirSignature b a.stub.sig = true) :
    stubForV2 b [a.stub] = some a.stub := by
  rw [stubForV2,name,ty]
  rfl

noncomputable def call (a : Service) (p : Program) (s : StateTb) :
    Option { u : StateTb // ordinary p s = .fault .unsupported → Exact [a.stub] p s (.step u) } :=
  match start : startQueryTb p s with
  | some (b,.step t) =>
    match frames : t.frames with
    | f :: caller :: rest =>
      match args : extractImmediateArgs ((f.frame.locals.drop 1).take b.argumentCount) with
      | some vs =>
        let q := Query.mk vs ⟨t.mem.allocations⟩
        let v := a.answer q
        let _ := inputOK b q
        let _ := outputOK b v q.callerMem
        if name : stringBeq b.identity a.stub.identity then
          if ty : bodyMatchesMirSignature b a.stub.sig then
            if safe : b.isUnsafe = false then
              if argOK : ValidEntryArgsTb b q then
                if resultOK : ValidMirReturnValTb b v q.callerMem then
                  match edge : returnQueryTb p b t f caller rest v with
                  | .step u =>
                    some ⟨u,fun h => Exact.query h start frames (selected name ty)
                      args safe argOK resultOK edge⟩
                  | _ => none
                else none
              else none
            else none
          else none
        else none
      | none => none
    | _ => none
  | _ => none

noncomputable def steps (a : Service) (p : Program) :
    Nat → StateTb → Option TerminalOut
  | 0, _ => none
  | n+1, s =>
    match ordinary p s with
    | .done o => some o
    | .step u => steps a p n u
    | .fault .undefined => none
    | .fault .unsupported =>
      match call a p s with
      | some u => steps a p n u.val
      | none => none

theorem path {a : Service} {p : Program} {s : StateTb} {o : TerminalOut} {fuel : Nat}
    (h : steps a p fuel s = some o) : Run [a.stub] p o s := by
  induction fuel generalizing s with
  | zero => cases h
  | succ n ih =>
    rw [steps] at h
    cases edge : ordinary p s with
    | done v =>
      rw (occs := .pos [1]) [edge] at h
      cases h
      exact .done (.done edge)
    | step u =>
      rw (occs := .pos [1]) [edge] at h
      exact .step (.step edge) (ih h)
    | fault f =>
      rw (occs := .pos [1]) [edge] at h
      cases f with
      | undefined => cases h
      | unsupported =>
        dsimp only at h
        cases service : call a p s with
        | none => rw [service] at h; cases h
        | some u =>
          rw [service] at h
          exact .step (u.property edge) (ih h)

noncomputable def check (a : Service) (p : Program) (q : Query) (fuel : Nat)
    (test : TerminalOut → Bool) : Bool :=
  match initStateTbWith p { bodyMeta := [] } q with
  | .error _ => false
  | .ok s =>
    match steps a p fuel s with
    | none => false
    | some result => test result

theorem sound {a : Service} {p : Program} {q : Query} {fuel : Nat} {test : TerminalOut → Bool}
    (h : check a p q fuel test = true) :
    WellFormedWithQueriesTb [a.stub] p q ∧ ¬ DivergesWithQueriesTb [a.stub] p q ∧
      ∃ o, test o = true ∧ ∀ x, ReachesQueryResultTb [a.stub] p q (.done x) ↔ x = o := by
  unfold check at h
  cases init : initStateTbWith p { bodyMeta := [] } q with
  | error _ => rw [init] at h; cases h
  | ok s =>
    rw [init] at h
    dsimp only at h
    cases eq : steps a p fuel s with
    | none => rw [eq] at h; cases h
    | some r =>
      rw [eq] at h
      let ⟨safe,term,done,unique⟩ := (path eq).complete init
      exact ⟨safe,term,r,h,fun x => ⟨unique x,fun he => by rw [he]; exact done⟩⟩

end QueryRun
