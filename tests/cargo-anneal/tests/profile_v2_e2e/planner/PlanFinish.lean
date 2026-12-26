-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanWidth

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

abbrev disposition : EnumTy := ⟨1713722902,.isize,true,.scalar .i8 false,[0,1,2]⟩
abbrev action (i : Nat) := Val.enumVal disposition i
abbrev result (n i : Nat) := Val.tuple [usize n,action i]

theorem validResult {n i : Nat} (hn : n < Retained.limit)
    (hi : checkValV2 (action i) ty_1 = true) :
    checkValV2 (result n i) ty_2 = true := by
  change (checkValV2 (usize n) unsigned && (checkValV2 (action i) ty_1 && true)) = true
  rw [valid hn,hi]
  rfl

namespace Frame

abbrev ending (f : Frame) (out n b disposition test count copy service : LocalSlot) :=
  f.slots out n b dead dead dead disposition test dead dead dead dead dead dead dead dead
    count copy service

abbrev endTags (f : Frame) (tag : TbTagVal) :=
  f.tags .none .none .none .none .none .none tag

abbrev doneTags (f : Frame) (tag : TbTagVal) :=
  [TbTagVal.seq [.none,.none],f.helperTag,f.leafTag,f.indicesTag,.none,.none,.none,.none,
    .none,.none,.none,.none,.none,.none,.none,.none,.none,.none,.none,.none,.none,tag]

abbrev decided (f : Frame) (s : StateTb) (n b i : Nat) (service : LocalSlot) (tag : TbTagVal) :=
  f.k.atPc s f.id 11 0
    (f.ending unset (word n) (word b) (live (action i)) unset dead dead service) (f.endTags tag)

abbrev resultSlots (f : Frame) (n i : Nat) (service : LocalSlot) :=
  f.ending (live (result n i)) dead dead dead dead dead dead service

abbrev finished (f : Frame) (s : StateTb) (n i : Nat) (service : LocalSlot) (tag : TbTagVal) :=
  f.k.atPc s f.id 11 11 (f.resultSlots n i service) (f.doneTags tag)

private theorem assemble (f : Frame) (s : StateTb) {n i : Nat} (b : Nat)
    (service : LocalSlot) (tag : TbTagVal) (hn : n < Retained.limit)
    (hi : checkValV2 (action i) ty_1 = true) :
    let ready := f.ending unset (word n) (word b) (live (action i)) dead (word n)
      (live (action i)) service
    let complete := f.ending (live (result n i)) (word n) (word b) (live (action i))
      dead unset unset service
    evalStepTbWith f.prog {} 0 (f.k.atPc s f.id 11 5 ready (f.endTags tag)) =
      .step (f.k.atPc s f.id 11 6 complete (f.doneTags tag)) := by
  let packed := f.ending unset (word n) (word b) (live (action i)) dead unset unset service
  have pass : checkValV2List [usize n,action i] [unsigned,ty_1] = true := validResult hn hi
  dsimp only
  have build : ∀ st,
      evalRvalueTb {} (some 0) f.method.locals
        (f.ending unset (word n) (word b) (live (action i)) dead (word n) (live (action i)) service)
        (f.endTags tag) st ty_2 (.aggregateStruct ty_2
          [.move (localPlace 19),.move (localPlace 20)]) [] =
        .ok (result n i,.seq [.none,.none],packed,f.endTags tag,st) := by
    intro st
    have e : (if !true || !checkValV2List [usize n,action i] [unsigned,ty_1]
        then Except.error FaultKind.unsupported
        else .ok (result n i,TbTagVal.seq [.none,.none],packed,f.endTags tag,st)) =
        .ok (result n i,.seq [.none,.none],packed,f.endTags tag,st) := by
      rw [pass]
      rfl
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> exact e
  cases f with
  | mk kind _ _ _ _ _ _ _ _ =>
    cases kind <;> exact assignAt rfl rfl rfl rfl rfl rfl (build _) (validResult hn hi)
      rfl rfl rfl rfl

/-- Assemble the exact fieldless enum and retained count, without
discarding the live receiver or caller tags. -/
theorem finish (f : Frame) (s : StateTb) {n i : Nat} (b : Nat)
    (service : LocalSlot) (tag : TbTagVal) (hn : n < Retained.limit)
    (hi : checkValV2 (action i) ty_1 = true) :
    Steps f.prog (f.decided s n b i service tag) (f.finished s n i service tag) := by
  let stage := fun pc x y => f.k.atPc s f.id 11 pc
    (f.ending unset (word n) (word b) (live (action i)) dead x y service) (f.endTags tag)
  let post := fun pc a b i x y => f.k.atPc s f.id 11 pc
    (f.ending (live (result n i)) a b (live (action i)) dead x y service) (f.doneTags tag)
  have setup : Steps f.prog (f.decided s n b i service tag) (stage 2 unset dead) := by
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> exact Steps.move rfl (.one rfl)
  have a : Steps f.prog (stage 2 unset dead) (stage 3 (word n) dead) := by
    cases f with
    | mk kind _ _ _ _ _ _ _ _ =>
      cases kind <;> exact Steps.one
        (assignAt rfl rfl rfl rfl rfl rfl rfl (valid hn) rfl rfl rfl rfl)
  have next : Steps f.prog (stage 3 (word n) dead) (stage 4 (word n) unset) := by
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> exact .one rfl
  have choice : Steps f.prog (stage 4 (word n) unset) (stage 5 (word n) (live (action i))) := by
    cases f with
    | mk kind _ _ _ _ _ _ _ _ =>
      cases kind <;> exact Steps.one
        (assignAt rfl rfl rfl rfl rfl rfl rfl hi rfl rfl rfl rfl)
  have packed : Steps f.prog (stage 5 (word n) (live (action i)))
      (post 6 (word n) (word b) i unset unset) := .one (f.assemble s b service tag hn hi)
  have clean : Steps f.prog (post 6 (word n) (word b) i unset unset)
      (f.finished s n i service tag) := by
    cases f with
    | mk kind _ _ _ _ _ _ _ _ =>
      cases kind <;> exact Steps.move rfl (Steps.move rfl
        (Steps.move rfl (Steps.move rfl (.one rfl))))
  exact setup.thenDo (a.thenDo (next.thenDo (choice.thenDo (packed.thenDo clean))))

theorem empty (f : Frame) (s : StateTb) (b : Nat) :
    Steps f.prog (f.branch s 2 0 b) (f.finished s 0 0 unset .none) := by
  have zero : Steps f.prog (f.branch s 2 0 b) (f.decided s 0 b 0 unset .none) := by
    cases f with
    | mk kind _ _ _ _ _ _ _ _ =>
      cases kind <;> exact Steps.move rfl (Steps.move rfl (.one rfl))
  exact zero.thenDo (f.finish s b unset .none (by decide) rfl)

end Frame
end Removals.Plan
