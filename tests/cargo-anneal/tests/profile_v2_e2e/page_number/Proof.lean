-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Init.Data.List.Basic
import Expected
import PageReturn
import Anneal.Framework

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.MirWp Anneal.Framework Anneal.InitLemmas Anneal.Redb
open Branch Captured

private theorem caller (q : Query) (hq : ValidEntryArgsTb body_0 q) :
    ∃ xs : Bytes, q.args = [array xs] ∧ xs.length = 8 ∧
      WellFormedTbWith prog tbProgramMeta q ∧ ¬ DivergesTbWith prog tbProgramMeta q ∧
      ∀ out, BehaviorTbWith prog tbProgramMeta q out →
        out = .returned ⟨number xs,q.callerMem⟩ := by
  cases q with
  | mk args cm =>
    let ⟨xs,eq,size⟩ := input_checked hq.2.1
    change args = [array xs] at eq
    subst args
    let ⟨safe,term,res⟩ := returns hq.1 size
    exact ⟨xs,rfl,size,safe,term,fun o => (res o).mp⟩

theorem verify : Expected.claim := by
  dsimp only [Expected.claim, UnitMirEnvelopeTheorem, MirEnvelopeHolds,
    mirEnvelopeModel, EnvelopeTheorem, mkEnvelope, AllSpecLaws, NoDupStrings,
    List.map, List.append]
  refine ⟨rfl, (fun _ => List.Mem.head _),
      ⟨⟨ne_string_of_len_beq_false rfl, rfl, ?_, rfl,
          fun _ => List.Mem.head _, ⟨rfl, .tail _ (.head _)⟩, ?_, ?_⟩,
        ?_, ⟨ne_string_of_len_beq_false rfl, absurd_mem_nil, True.intro⟩,
        ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩,
      True.intro, True.intro⟩
  · intro id b hb
    cases id with
    | zero =>
      injection hb with he
      subst he
      rfl
    | succ _ =>
      dsimp [Captured.program, Trusted.MirSemantics.getElem?] at hb
      cases hb
  · intro cs h
    cases h with
    | head => exact ⟨rfl, absurd_mem_nil⟩
    | tail _ t =>
      cases t with
      | head =>
        refine ⟨rfl, ?_⟩
        intro g hg
        cases hg with
        | head => exact .tail _ (.tail _ (.tail _ (.head _)))
        | tail _ n => cases n
      | tail _ n => cases n
  · intro g hg
    exact .tail _ (.tail _ (.tail _ hg))
  · intro e h
    cases h with
    | head => exact ⟨List.Mem.head _, fun _ => ⟨.tail _ (.head _), rfl, rfl⟩⟩
    | tail _ n => cases n
  · intro e h
    cases h with
    | head =>
      refine ⟨0, Captured.body_0, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · intro g hg
        cases hg with
        | head => exact .tail _ (.tail _ (.head _))
        | tail _ n => cases n
      · intro q hq _
        let ⟨_,_,_,safe,_,_⟩ := caller q hq
        exact safe
      · intro q hq _
        let ⟨xs,eq,size,_,terminates,done⟩ := caller q hq
        refine ⟨fun _ => terminates, ?_, ?_, ?_⟩
        · intro r mem ⟨o,ho,he⟩
          rw [done o ho] at he
          injection he with hr hm
          subst r mem
          exact ⟨⟨valid size,hq.1,rfl,rfl,rfl,rfl⟩,rfl,xs,eq,size,rfl⟩
        · intro m ⟨o,ho,he⟩
          rw [done o ho] at he
          cases he
        · intro m ⟨o,ho,he⟩
          rw [done o ho] at he
          cases he
      · exact Or.inl ⟨rfl, Or.inl ⟨⟨[array [0,0,0,0,0,0,0,0]],{}⟩,
          ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩,
          ⟨fun he => Bool.noConfusion he,True.intro⟩⟩⟩
    | tail _ n => cases n
  · intro id b hb
    cases id with
    | zero =>
      injection hb with he
      subst he
      exact List.Mem.head _
    | succ _ =>
      dsimp [Captured.program, Trusted.MirSemantics.getElem?] at hb
      cases hb

end Proof
