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
import SizeReturn
import Anneal.Framework

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.MirWp Anneal.Framework Anneal.InitLemmas
open SizeQuery Captured

private def exampleQuery : Query :=
  ⟨[.ptr ⟨some 1,0,.isize⟩], ⟨[⟨1,3,.shared,List.replicate 16 (.init 0),true⟩]⟩⟩

theorem verify : Expected.claim := by
  dsimp only [Expected.claim, UnitMirEnvelopeTheorem, MirEnvelopeHolds,
    mirEnvelopeModel, EnvelopeTheorem, mkEnvelope, AllSpecLaws, NoDupStrings,
    List.map, List.append]
  refine ⟨rfl, (fun _ => List.Mem.head _),
      ⟨⟨ne_string_of_len_beq_false rfl, rfl, ?_, rfl,
          fun _ => List.Mem.head _, ⟨rfl, .tail _ (.head _)⟩, ?_, ?_⟩,
        ?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_⟩,
      True.intro, True.intro⟩
  · intro id b hb
    cases id with
    | zero => injection hb with he; subst he; rfl
    | succ id => cases id with
      | zero => injection hb with he; subst he; rfl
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
        | head => exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        | tail _ n => cases n
      | tail _ n => cases n
  · intro g hg
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (hg)))))
  · intro e h
    cases h with
    | head => exact ⟨List.Mem.head _, fun _ => ⟨.tail _ (.head _), rfl, rfl⟩⟩
    | tail _ n => cases n
  · refine ⟨ne_string_of_len_beq_false rfl, ?_, ne_string_of_len_beq_false rfl,
      absurd_mem_nil, True.intro⟩
    intro _ h
    cases h with
    | head => exact ne_string_of_len_beq_false rfl
    | tail _ n => cases n
  · intro e h
    cases h with
    | head =>
      refine ⟨0, Captured.body_0, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · intro g hg
        cases hg with
        | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        | tail _ n => cases n
      · intro q hq _
        exact (caller q hq).1
      · intro q hq _
        let ⟨_,term,done⟩ := caller q hq
        refine ⟨fun _ => term, ?_, ?_, ?_⟩
        · intro r mem ⟨o,ho,he⟩
          rw [done o ho] at he
          injection he with hr hm
          subst r mem
          exact ⟨⟨rfl,hq.1,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
        · intro m ⟨o,ho,he⟩
          rw [done o ho] at he
          cases he
        · intro m ⟨o,ho,he⟩
          rw [done o ho] at he
          cases he
      · exact Or.inl ⟨rfl, Or.inl ⟨exampleQuery,⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩,
          ⟨fun he => Bool.noConfusion he,True.intro⟩⟩⟩
    | tail _ n => cases n
  · intro s h
    cases h with
    | head =>
      refine ⟨1, Captured.body_1, rfl, rfl, rfl, rfl, ?_,
        .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), ?_⟩
      · intro g hg
        cases hg with
        | head => exact .tail _ (.tail _ (.tail _ (.head _)))
        | tail _ t => cases t with
          | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
          | tail _ n => cases n
      · intro q hq _
        exact Or.inr (Or.inl ⟨value,q.callerMem,⟨rfl,hq.1,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩)
    | tail _ n => cases n
  · intro id b hb
    cases id with
    | zero =>
      injection hb with he
      subst he
      exact List.Mem.head _
    | succ id => cases id with
      | zero =>
        injection hb with he
        subst he
        exact List.Mem.tail _ (List.Mem.head _)
      | succ _ =>
        dsimp [Captured.program, Trusted.MirSemantics.getElem?] at hb
        cases hb

end Proof
