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
import RootResult
import Anneal.Framework

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.MirWp Anneal.Framework Anneal.InitLemmas Anneal.Redb
open Branch Captured

-- Keep the shift comparison on natural numbers. Comparing two arrays
-- after expanding all eight digits obscures an incorrect order field.
private theorem encoded (r i o : Nat) :
    wire (packed r i o) = Spec.wire r i o := by
  have hp : packed r i o = Spec.packed r i o := by
    unfold Spec.packed packed order
    refine congrArg (fun w => row r i + top5 o * w) ?_
    decide
  rw [hp]
  exact wire_exact _

theorem verify : Expected.claim := by
  dsimp only [Expected.claim, UnitMirEnvelopeTheorem, MirEnvelopeHolds,
    mirEnvelopeModel, EnvelopeTheorem, mkEnvelope, AllSpecLaws, NoDupStrings,
    List.map, List.append]
  refine ⟨rfl, (fun _ => List.Mem.head _),
      ⟨⟨ne_string_of_len_beq_false rfl, rfl, ?_, rfl,
          fun _ => List.Mem.head _, ⟨rfl, .tail _ (.head _)⟩, ?_, ?_⟩,
        ?_, ?_,
        ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩,
      True.intro, True.intro⟩
  · intro id b hb
    cases id with
    | zero =>
      injection hb with he
      subst he
      exact rfl
    | succ id =>
      cases id with
      | zero =>
        injection hb with he
        subst he
        exact rfl
      | succ id =>
        cases id with
        | zero =>
          injection hb with he
          subst he
          exact rfl
        | succ id =>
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
    | tail _ h =>
      cases h with
      | head => exact ⟨List.Mem.head _, fun _ => ⟨.tail _ (.head _), rfl, rfl⟩⟩
      | tail _ h =>
        cases h with
        | head => exact ⟨List.Mem.head _, fun _ => ⟨.tail _ (.head _), rfl, rfl⟩⟩
        | tail _ n => cases n
  · refine ⟨ne_string_of_len_beq_false rfl, ?_, ne_string_of_len_beq_false rfl, ?_,
      ne_string_of_len_beq_false rfl, absurd_mem_nil, True.intro⟩
    · intro _ h
      cases h with
      | head => exact ne_string_of_len_beq_false rfl
      | tail _ t =>
        cases t with
        | head => exact ne_string_of_len_beq_false rfl
        | tail _ n => cases n
    · intro _ h
      cases h with
      | head => exact ne_string_of_len_beq_false rfl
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
        exact (Branch.header q hq).1.1
      · intro q hq _
        let ⟨⟨_,terminates,done⟩,valid⟩ := Branch.header q hq
        refine ⟨fun _ => terminates, ?_, ?_, ?_⟩
        · intro result mem ⟨o₁,ho₁,he⟩
          rw [(done o₁).mp ho₁] at he
          injection he with hv hm
          subst result mem
          exact ⟨valid,rfl,rfl⟩
        · intro m ⟨o₁,ho₁,he⟩
          rw [(done o₁).mp ho₁] at he
          cases he
        · intro m ⟨o₁,ho₁,he⟩
          rw [(done o₁).mp ho₁] at he
          cases he
      · exact Or.inl ⟨rfl, Or.inl ⟨⟨fields 0 0 0 0 0,{}⟩,
          ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩,
          ⟨fun he => Bool.noConfusion he,True.intro⟩⟩⟩
    | tail _ h =>
      cases h with
      | head =>
        refine ⟨1, Captured.body_1, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · intro g hg
          cases hg with
          | head => exact .tail _ (.tail _ (.head _))
          | tail _ n => cases n
        · intro q hq _
          exact (Branch.number q hq).1.1
        · intro q hq _
          let ⟨⟨_,terminates,done⟩,valid⟩ := Branch.number q hq
          refine ⟨fun _ => terminates, ?_, ?_, ?_⟩
          · intro result mem ⟨o₁,ho₁,he⟩
            rw [(done o₁).mp ho₁] at he
            injection he with hv hm
            subst result mem
            exact ⟨valid,rfl,rfl⟩
          · intro m ⟨o₁,ho₁,he⟩
            rw [(done o₁).mp ho₁] at he
            cases he
          · intro m ⟨o₁,ho₁,he⟩
            rw [(done o₁).mp ho₁] at he
            cases he
        · exact Or.inl ⟨rfl, Or.inl ⟨⟨parts 0 0 0,{}⟩,
            ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩,
            ⟨fun he => Bool.noConfusion he,True.intro⟩⟩⟩
      | tail _ h =>
        cases h with
        | head =>
          refine ⟨2, Captured.body_2, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
          · intro g hg
            cases hg with
            | head => exact .tail _ (.tail _ (.head _))
            | tail _ n => cases n
          · intro q hq _
            let ⟨_,_,_,_,_,_,_,ok,_⟩ := Branch.encoder q hq
            exact ok.1
          · intro q hq _
            let ⟨r,i,o,hr,hi,horder,eq,⟨_,terminates,done⟩,valid⟩ := Branch.encoder q hq
            refine ⟨fun _ => terminates, ?_, ?_, ?_⟩
            · intro result mem ⟨o₁,ho₁,he⟩
              rw [(done o₁).mp ho₁] at he
              injection he with hv hm
              subst result mem
              exact ⟨valid,rfl,r,i,o,hr,hi,horder,eq,encoded r i o⟩
            · intro m ⟨o₁,ho₁,he⟩
              rw [(done o₁).mp ho₁] at he
              cases he
            · intro m ⟨o₁,ho₁,he⟩
              rw [(done o₁).mp ho₁] at he
              cases he
          · exact Or.inl ⟨rfl, Or.inl ⟨⟨[page 0 0 0],{}⟩,
              ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩,
              ⟨fun he => Bool.noConfusion he,True.intro⟩⟩⟩
        | tail _ h =>
          cases h
  · intro id b hb
    cases id with
    | zero =>
      injection hb with he
      subst he
      exact List.Mem.head _
    | succ id =>
      cases id with
      | zero =>
        injection hb with he
        subst he
        exact .tail _ (.head _)
      | succ id =>
        cases id with
        | zero =>
          injection hb with he
          subst he
          exact .tail _ (.tail _ (.head _))
        | succ id =>
          dsimp [Captured.program, Trusted.MirSemantics.getElem?] at hb
          cases hb

end Proof
