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
import Anneal.MirWp
import Anneal.MirWp.V2ReturnMem
import Anneal.MirWp.V2StepShield
import Anneal.Framework

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.MirWp Anneal.Framework

private noncomputable abbrev prog := entryProgForBody Captured.program 0
private abbrev params := [MirTy.ref .shared Captured.ty_0, .int .i32 false]
private abbrev byte (x : BitVec 128) := Val.scalar ⟨.i8, false, x⟩
private abbrev uninit := LocalSlot.immediate none
private abbrev live (v : Val) := LocalSlot.immediate (some v)
private noncomputable abbrev atPc (cm : CallerMemory) (b i : Nat)
    (locals : List LocalSlot) :=
  stateV2 (frameV2 0 b i locals) cm (entryMemoryWithCaller cm)

private theorem byte_witness (q : Query)
    (h : validCallerMemory q.callerMem = true) :
    ∃ v, ValidMirReturnValV2 Captured.body_1 v q.callerMem ∧
      (match v with
       | .scalar x => Spec.allowedTag (x.bits.toNat == 1) (Spec.leaf q)
       | _ => False) := by
  cases Spec.leaf q with
  | false => exact ⟨byte 0, ⟨rfl, h, rfl, rfl, rfl⟩, rfl⟩
  | true => exact ⟨byte 1, ⟨rfl, h, rfl, rfl, rfl⟩, rfl⟩

private theorem read_only (x y : Val) (cm : CallerMemory)
    (h : ValidEntryArgsV2 Captured.body_0 ⟨[x,y], cm⟩) :
    StubRunsV2 Spec.specs.stubs prog
      (fun o => o = .returned ⟨.bool (Spec.leaf ⟨[x,y], cm⟩), cm⟩)
      (atPc cm 0 5 [uninit, live x, live y, uninit, live x, live y]) := by
  let q : Query := ⟨[x,y], cm⟩
  let m := entryMemoryWithCaller cm
  let saved := frameV2 0 0 5 [uninit, live x, live y, uninit, uninit, uninit]
  let f : FrameState :=
    ⟨1, 0, 0, [uninit, live x, live y], none, some ⟨3, []⟩, some 1⟩
  have hArgs : checkArgsMatchV2 [x,y] params = true := h.2.1
  have hRefs : refsValidInMemList m params [x,y] = true := h.2.2.1
  have hDisj : spansPairwiseDisjoint (valueAccessSpansList m params [x,y])
      = true := h.2.2.2.1
  have start :
      startStubCallV2 prog
        (atPc cm 0 5 [uninit, live x, live y, uninit, live x, live y]) =
        some (Captured.body_1, .step ⟨[f, saved], cm, m⟩) := by
    change some (Captured.body_1,
      if !checkArgsMatchV2 [x,y] params then
        (StepResult.fault .unsupported : StepResult State TerminalOut)
      else if !refsValidInMemList m params [x,y] ||
          !spansPairwiseDisjoint (valueAccessSpansList m params [x,y]) then
        .fault .undefined
      else .step ⟨[f, saved], cm, m⟩) = _
    rw [hArgs, hRefs, hDisj]
    rfl
  refine StubRunsV2.readOnlyCall start rfl rfl
    (entryMemoryWithCaller_fresh cm) rfl rfl h
    ⟨fun he => Bool.noConfusion he, True.intro⟩ (byte_witness q h.1) ?_
  intro v hv hp
  have check : checkValV2 v (.int .i8 false) = true := hv.1
  let ⟨bits, hval, trunc⟩ := checkValV2_int_iff.mp check
  subst v
  have hbit : (bits.toNat == 1) = Spec.leaf q := by
    have allowed : Spec.allowedTag (bits.toNat == 1) (Spec.leaf q) := hp
    unfold Spec.allowedTag at allowed
    cases a : (bits.toNat == 1) <;> cases e : Spec.leaf q <;>
      rw [a, e] at allowed <;> cases allowed <;> rfl
  let val := byte bits
  refine ⟨atPc cm 1 0 [uninit, live x, live y, live val, uninit, uninit],
    ?_, ?_⟩
  · refine evalReturnToCallerV2_call_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl ?_
    change writePlaceDestV2 saved.locals m (.local 3) (.int .i8 false)
      (byte bits) = _
    unfold writePlaceDestV2
    rw [show checkValV2 (byte bits) (.int .i8 false) = true from check]
    rfl
  · let ret := live (.bool (Spec.leaf q))
    refine StubRunsV2.step (t := atPc cm 1 1
      [uninit, live x, live y, live val, uninit, .dead]) rfl rfl ?_
    refine StubRunsV2.step (t := atPc cm 1 2
      [uninit, live x, live y, live val, .dead, .dead]) rfl rfl ?_
    refine StubRunsV2.step (t := atPc cm 1 3
      [ret, live x, live y, uninit, .dead, .dead]) rfl ?_ ?_
    · have hb : (decodeScalar ⟨.i8, false, bits⟩ == 1) = Spec.leaf q := by
        change (Int.ofNat (truncateBits .i8 bits).toNat == 1) = _
        rw [trunc]
        have eq : ∀ n : Nat, (Int.ofNat n == 1) = (n == 1) := by
          intro n
          cases n with
          | zero => rfl
          | succ n => cases n <;> rfl
        rw [eq]
        exact hbit
      change _ = StepResult.step (atPc cm 1 3
        [live (.bool (Spec.leaf q)), live x, live y, uninit, .dead, .dead])
      rw [← hb]
      rfl
    · refine StubRunsV2.step (t := atPc cm 1 4
        [ret, live x, live y, .dead, .dead, .dead]) rfl rfl ?_
      exact StubRunsV2.done rfl
        (evalStepV2_return_entry_ok h.1 rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl) rfl

private theorem caller (q : Query)
    (h : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedWithStubsV2 Spec.specs.stubs prog q ∧
    ¬ DivergesWithStubsV2 Spec.specs.stubs prog q ∧
    ∀ out, ReachesStubResultV2 Spec.specs.stubs prog q (.done out) →
      out = .returned ⟨.bool (Spec.leaf q), q.callerMem⟩ := by
  cases q with
  | mk args cm =>
    have hm : checkArgsMatchV2 args params = true := h.2.1
    let ⟨x, xs, hx, vx, rest⟩ := checkArgsMatchV2_cons_iff.mp hm
    let ⟨y, ys, hy, vy, hend⟩ := checkArgsMatchV2_cons_iff.mp rest
    have nil := checkArgsMatchV2_nil_iff.mp hend
    subst args xs ys
    let ⟨ptr, eq, _⟩ := (checkValV2_ref_sized_iff rfl rfl).mp vx
    let m := entryMemoryWithCaller cm
    have ref : refValidInMem m .shared Captured.ty_0 x = .ok () := by
      have ok : refsValidInMemList m params [x,y] = true := h.2.2.1
      rw [eq] at ok ⊢
      dsimp only [params, refsValidInMemList, refsValidInMem] at ok
      cases he : refValidInMem m .shared Captured.ty_0 (.ptr ptr) with
      | error _ => rw [he] at ok; cases ok
      | ok u => cases u; rfl
    refine StubRunsV2.verify (s := atPc cm 0 0
      [uninit, live x, live y, .dead, .dead, .dead]) ?_
      (initStateV2_ok_of_admitted rfl rfl h)
    refine StubRunsV2.step (t := atPc cm 0 1
      [uninit, live x, live y, uninit, .dead, .dead]) rfl rfl ?_
    refine StubRunsV2.step (t := atPc cm 0 2
      [uninit, live x, live y, uninit, uninit, .dead]) rfl rfl ?_
    refine StubRunsV2.step (t := atPc cm 0 3
      [uninit, live x, live y, uninit, live x, .dead]) rfl ?_ ?_
    · refine evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_ref_deref_ok rfl rfl rfl ref) ?_
      unfold writePlaceDestV2
      rw [vx]
      rfl
    · refine StubRunsV2.step (t := atPc cm 0 4
        [uninit, live x, live y, uninit, live x, uninit]) rfl rfl ?_
      refine StubRunsV2.step (t := atPc cm 0 5
        [uninit, live x, live y, uninit, live x, live y]) rfl ?_
        (read_only x y cm h)
      refine evalStepV2_assign_local rfl rfl rfl rfl
        (v := y) (l1 := [uninit, live x, live y, uninit, live x, uninit])
        (m1 := m) rfl ?_
      unfold writePlaceDestV2
      rw [vy]
      rfl

private def exampleQuery : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩,
              .scalar ⟨.i32, false, BitVec.ofNat 128 2⟩]
    callerMem := ⟨[⟨1, 3, .shared, [.init 255, .init 0, .init 0, .init 0,
      .init 0, .init 0, .init 0, .init 0], true⟩]⟩ }

theorem verify : Expected.claim := by
  dsimp only [Expected.claim, UnitMirEnvelopeTheorem, MirEnvelopeHolds,
    mirEnvelopeModel, EnvelopeTheorem, mkEnvelope, AllSpecLaws, NoDupStrings,
    List.map, List.append]
  refine ⟨rfl, (fun _ => List.Mem.head _),
      ⟨⟨nonEmpty_profile_v2_id, rfl, ?_, rfl,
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
    | tail _ t => cases t with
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
        let ⟨_, terminates, result⟩ := caller q hq
        refine ⟨fun _ => terminates, ?_, ?_, ?_⟩
        · intro r mem ⟨o, ho, he⟩
          rw [result o ho] at he
          injection he with hr hm
          subst r mem
          exact ⟨⟨rfl, hq.1, rfl, rfl, rfl⟩, rfl, rfl⟩
        · intro m ⟨o, ho, he⟩
          rw [result o ho] at he
          cases he
        · intro m ⟨o, ho, he⟩
          rw [result o ho] at he
          cases he
      · exact Or.inl ⟨rfl, Or.inl ⟨exampleQuery, ⟨rfl, rfl, rfl, rfl, rfl⟩,
          ⟨fun he => Bool.noConfusion he, True.intro⟩⟩⟩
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
        let ⟨v, hv, hpost⟩ := byte_witness q hq.1
        exact Or.inr (Or.inl ⟨v, q.callerMem, hv, rfl, hpost⟩)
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
