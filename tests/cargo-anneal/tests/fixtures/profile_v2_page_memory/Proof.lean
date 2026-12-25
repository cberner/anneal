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
import Anneal.InitLemmas
import Anneal.Stdlib.Slice
import Anneal.MirWp
import Anneal.MirWp.V2ReturnMem
import Anneal.MirWp.V2StepShield
import Anneal.Framework

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.MirWp Anneal.Framework
open Anneal.InitLemmas
open Captured
open Anneal.Stdlib Anneal.Stdlib.Slice

private noncomputable abbrev prog := entryProgForBody program 0
private abbrev handle : MirTy := .opaqueHandle ⟨1025490107, 24, 3, []⟩
private abbrev params := [MirTy.ref .shared handle]
private abbrev slice : MirTy := .ref .shared (.slice (.int .i8 false))
private abbrev uninit := LocalSlot.immediate none
private abbrev live (v : Val) := LocalSlot.immediate (some v)
private noncomputable abbrev atPc (cm : CallerMemory) (b i : Nat)
    (locals : List LocalSlot) :=
  stateV2 (frameV2 0 b i locals) cm (entryMemoryWithCaller cm)

private noncomputable def result (q : Query) : TerminalOut :=
  match Spec.page q with
  | none => .aborted q.callerMem
  | some (_, _, tag) => .returned ⟨.bool (Nat.beq tag.toNat 1), q.callerMem⟩

-- Recover the actual allocation and tag from the model, independently
-- of how the MIR reads it. No assumptions about adjacent bytes are made.
private theorem lookup {q : Query} {id : AllocId} {n : UInt64} {b : UInt8}
    (h : Spec.page q = some (id, n, b)) :
    ∃ a rest, findAllocation id q.callerMem.allocations = some a ∧
      a.live = true ∧ a.bytes = .init b none :: rest ∧
      n.toNat = a.bytes.length ∧ 0 < n.toNat ∧
      refsValidInMem (entryMemoryWithCaller q.callerMem) slice (Spec.view id n) = true := by
  unfold Spec.page at h
  cases eid : Spec.pageId q with
  | none => rw [eid] at h; cases h
  | some i =>
    rw [eid] at h
    dsimp only at h
    cases e : findAllocation i q.callerMem.allocations with
    | none => rw [e] at h; cases h
    | some a =>
      rw [e] at h
      dsimp only at h
      cases bs : a.bytes with
      | nil => rw [bs] at h; cases h
      | cons x rest =>
        rw [bs] at h
        cases x with
        | uninit => cases h
        | init t ptr =>
          cases ptr with
          | some _ => cases h
          | none =>
            let len := UInt64.ofNat (AllocByte.init t none :: rest).length
            let ok := a.live && Nat.beq len.toNat (AllocByte.init t none :: rest).length &&
              Nat.blt 0 len.toNat &&
              refsValidInMem (entryMemoryWithCaller q.callerMem) slice (Spec.view i len)
            change (if ok then some (i, len, t) else none) = _ at h
            cases good : ok with
            | false => rw [good] at h; cases h
            | true =>
              rw [ite_bool_true good] at h
              injection h with data
              injection data with same more
              injection more with size tag
              subst id n b
              let ⟨h₁, hr⟩ := (Bool.and_eq_true _ _).mp good
              let ⟨h₂, hn⟩ := (Bool.and_eq_true _ _).mp h₁
              let ⟨hl, hs⟩ := (Bool.and_eq_true _ _).mp h₂
              exact ⟨a, rest, e, hl, bs, (nat_eq_of_beq hs).trans
                (congrArg List.length bs.symm), (nat_blt_iff _ _).mp hn, hr⟩

private theorem memory_witness (q : Query)
    (h : validCallerMemory q.callerMem = true) :
    ∃ v, ValidMirReturnValV2 body_1 v q.callerMem ∧ Spec.allowed v (Spec.memory q) := by
  refine ⟨Spec.memory q, ?_, rfl⟩
  unfold Spec.memory
  cases he : Spec.page q with
  | none => exact ⟨rfl, h, rfl, rfl, rfl⟩
  | some t =>
    let ⟨id, n, b⟩ := t
    let ⟨a, _, found, _, _, _, _, valid⟩ := lookup he
    refine ⟨rfl, h, ?_, valid, rfl⟩
    change (findAllocation id q.callerMem.allocations).isSome && true = true
    rw [found]
    rfl

private theorem reserve (q : Query) :
    reserveStubReturnV2 (entryMemoryWithCaller q.callerMem) (Spec.memory q) =
      entryMemoryWithCaller q.callerMem := by
  unfold Spec.memory
  cases he : Spec.page q with
  | none => rfl
  | some t =>
    let ⟨id, n, b⟩ := t
    let ⟨a, _, found, _⟩ := lookup he
    have le := entryMemoryWithCaller_nextAllocId_ge_succ found
    cases id with
    | zero => rfl
    | succ id =>
      let m := entryMemoryWithCaller q.callerMem
      change { m with nextAllocId := Nat.max m.nextAllocId (id + 2) } = m
      have fresh : Nat.max m.nextAllocId (id + 2) = m.nextAllocId := by
        change (if m.nextAllocId ≤ id + 2 then id + 2 else m.nextAllocId) = _
        cases Nat.lt_or_ge (id + 2) m.nextAllocId with
        | inl lt => rw [ite_eq_right (Nat.not_le_of_gt lt)]
        | inr ge => rw [ite_eq_left ge]; exact Nat.le_antisymm le ge
      rw [fresh]


private noncomputable abbrev word (n : Nat) := live (.scalar (mkUint .isize n))
private noncomputable abbrev tagged (b : UInt8) := live (.scalar (mkUint .i8 b.toNat))
private noncomputable abbrev checked (x v : Val) (n : UInt64) :=
  [uninit, live x, uninit, live v, .dead, word 0, word n.toNat, uninit]

private theorem tag_eq (b : UInt8) :
    (decodeScalar (mkUint .i8 b.toNat) == 1) = Nat.beq b.toNat 1 := by
  rw [stdlib_decodeScalar_eq_uintVal rfl, uintVal_mkUint,
    nat_mod_eq_of_lt (show b.toNat < uintMod .i8 from u8_toNat_lt b)]
  have eq : ∀ x, (Int.ofNat x == 1) = Nat.beq x 1 := by
    intro x
    cases x with
    | zero => rfl
    | succ y => cases y <;> rfl
  exact eq _

-- After the bounds check, read the first byte of the selected allocation.
private theorem read_tag {cm : CallerMemory} {x : Val} {id : AllocId}
    {n : UInt64} {b : UInt8} (hc : validCallerMemory cm = true)
    (hp : Spec.page ⟨[x], cm⟩ = some (id, n, b)) :
    StubRunsV2 Spec.specs.stubs prog
      (fun o => o = .returned ⟨.bool (Nat.beq b.toNat 1), cm⟩)
      (atPc cm 2 0 (checked x (Spec.view id n) n)) := by
  let ⟨a, bs, found, hl, hb, _, hn, _⟩ := lookup hp
  let p : PtrVal := ⟨some id, 0, .isize⟩
  let v := live (Spec.view id n)
  let l := word n.toNat
  have off : constantIndexOffset n.toNat 0 1 false = .ok 0 := by
    unfold constantIndexOffset
    rw [Nat.ble_eq_true_of_le hn, nat_blt_true hn]
    rfl
  have ib : isInBounds a 0 1 = true := by
    unfold isInBounds
    rw [hb]
    exact Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.zero_le _))
  have first : Trusted.MirSemantics.getElem? a.bytes 0 = some (.init b) := by
    rw [hb]
    rfl
  refine StubRunsV2.step (t := atPc cm 2 1
    [uninit, live x, tagged b, v, .dead, word 0, l, uninit]) rfl ?_ ?_
  · exact evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_read_u8_slice_resolved 3 (p := p) rfl rfl rfl
        off rfl found hl ib first)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint _ _) rfl rfl)
  · let y := live (.bool (Nat.beq b.toNat 1))
    refine StubRunsV2.step (t := atPc cm 2 2
      [y, live x, uninit, v, .dead, word 0, l, uninit]) rfl ?_ ?_
    · unfold y
      rw [← tag_eq]
      rfl
    · refine StubRunsV2.step (t := atPc cm 2 3
        [y, live x, uninit, v, .dead, .dead, l, uninit]) rfl rfl ?_
      refine StubRunsV2.step (t := atPc cm 2 4
        [y, live x, uninit, .dead, .dead, .dead, l, uninit]) rfl rfl ?_
      refine StubRunsV2.step (t := atPc cm 2 5
        [y, live x, .dead, .dead, .dead, .dead, l, uninit]) rfl rfl ?_
      exact StubRunsV2.done rfl
        (evalStepV2_return_entry_ok hc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

private noncomputable abbrev returned (x v : Val) :=
  [uninit, live x, uninit, live v, uninit, .dead, uninit, uninit]

-- The MIR checks the length before indexing, even though the resolved
-- allocation is known to contain a tag. An empty view aborts here.
private theorem bounds (x : Val) (cm : CallerMemory)
    (hc : validCallerMemory cm = true) :
    StubRunsV2 Spec.specs.stubs prog (fun o => o = result ⟨[x], cm⟩)
      (atPc cm 1 0 (returned x (Spec.memory ⟨[x], cm⟩))) := by
  let q : Query := ⟨[x], cm⟩
  let v := live (Spec.memory q)
  refine StubRunsV2.step (t := atPc cm 1 1
    [uninit, live x, uninit, v, .dead, .dead, uninit, uninit]) rfl rfl ?_
  refine StubRunsV2.step (t := atPc cm 1 2
    [uninit, live x, uninit, v, .dead, uninit, uninit, uninit]) rfl rfl ?_
  refine StubRunsV2.step (t := atPc cm 1 3
    [uninit, live x, uninit, v, .dead, word 0, uninit, uninit]) rfl rfl ?_
  unfold v result Spec.memory
  cases hp : Spec.page ⟨[x], cm⟩ with
  | none =>
    let empty := live (.slicePtr ⟨none, 1, .isize⟩ 0)
    refine StubRunsV2.step (t := atPc cm 1 4
      [uninit, live x, uninit, empty, .dead, word 0, word 0, uninit]) rfl rfl ?_
    refine StubRunsV2.step (t := atPc cm 1 5
      [uninit, live x, uninit, empty, .dead, word 0, word 0, live (.bool false)])
      rfl rfl ?_
    exact StubRunsV2.done (out := .aborted (extractCallerMemory cm (entryMemoryWithCaller cm)))
      rfl rfl (congrArg (fun m => TerminalOut.aborted m) (extractCallerMemory_entry cm hc))
  | some t =>
    let ⟨id, n, b⟩ := t
    let ⟨_, _, _, _, _, _, pos, valid⟩ := lookup hp
    let view := live (Spec.view id n)
    let size := word n.toNat
    have ref : refValidInMem (entryMemoryWithCaller cm) .shared
        (.slice (.int .i8 false)) (Spec.view id n) = .ok () := by
      unfold slice refsValidInMem at valid
      cases e : refValidInMem (entryMemoryWithCaller cm) .shared
          (.slice (.int .i8 false)) (Spec.view id n) with
      | error _ => rw [e] at valid; cases valid
      | ok u => cases u; rfl
    refine StubRunsV2.step (t := atPc cm 1 4
      [uninit, live x, uninit, view, .dead, word 0, size, uninit]) rfl ?_ ?_
    · exact evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_ptrMetadata_slice 3 rfl rfl rfl ref)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint _ _) rfl rfl)
    · refine StubRunsV2.step (t := atPc cm 1 5
        [uninit, live x, uninit, view, .dead, word 0, size, live (.bool true)]) rfl ?_ ?_
      · have lt := evalBinOp_lt_usize_u64 (mkUint .isize 0) n rfl rfl
        rw [show uintVal (mkUint .isize 0) = 0 from rfl, nat_blt_true pos] at lt
        exact evalStepV2_assign_local rfl rfl rfl rfl
          (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
            (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
            (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) lt) rfl
      · exact StubRunsV2.step rfl rfl (read_tag hc hp)

private noncomputable abbrev before (x y : Val) :=
  [uninit, live x, uninit, uninit, live y, .dead, uninit, uninit]

-- Supply a valid return on every input. Then prove the continuation
-- for every outcome allowed by both the postcondition and the frame.
private theorem call (x : Val) (cm : CallerMemory)
    (h : ValidEntryArgsV2 body_0 ⟨[x], cm⟩) :
    StubRunsV2 Spec.specs.stubs prog (fun o => o = result ⟨[x], cm⟩)
      (atPc cm 0 4 (before x x)) := by
  let q : Query := ⟨[x], cm⟩
  let m := entryMemoryWithCaller cm
  let saved := frameV2 0 0 4
    [uninit, live x, uninit, uninit, uninit, .dead, uninit, uninit]
  let f : FrameState :=
    ⟨1, 0, 0, [uninit, live x], none, some ⟨3, []⟩, some 1⟩
  have args : checkArgsMatchV2 [x] params = true := h.2.1
  have refs : refsValidInMemList m params [x] = true := h.2.2.1
  have disj : spansPairwiseDisjoint (valueAccessSpansList m params [x])
      = true := h.2.2.2.1
  have start : startStubCallV2 prog (atPc cm 0 4 (before x x)) =
      some (body_1, .step ⟨[f, saved], cm, m⟩) := by
    change some (body_1,
      if !checkArgsMatchV2 [x] params then
        (StepResult.fault .unsupported : StepResult State TerminalOut)
      else if !refsValidInMemList m params [x] ||
          !spansPairwiseDisjoint (valueAccessSpansList m params [x]) then
        .fault .undefined
      else .step ⟨[f, saved], cm, m⟩) = _
    rw [args, refs, disj]
    rfl
  refine StubRunsV2.readOnlyCall start rfl rfl
    (entryMemoryWithCaller_fresh cm) rfl rfl h
    ⟨fun he => Bool.noConfusion he, True.intro⟩ (memory_witness q h.1) ?_
  intro v hv hp
  have exactView : v = Spec.memory q := hp
  clear hp
  subst v
  refine ⟨atPc cm 1 0 (returned x (Spec.memory q)), ?_, bounds x cm h.1⟩
  have unchanged : reserveStubReturnV2 m (Spec.memory q) = m := reserve q
  rw [unchanged]
  have retRefs : refsValidInMem m slice (Spec.memory q) = true := hv.2.2.2.1
  have retDisj : spansPairwiseDisjoint (valueAccessSpans m slice (Spec.memory q)) =
      true := bool_and_right hv.2.2.2.2
  refine evalReturnToCallerV2_call_ok rfl rfl rfl rfl retRefs retDisj
    rfl rfl rfl rfl rfl rfl rfl rfl ?_
  change writePlaceDestV2 saved.locals m (.local 3) slice (Spec.memory q) = _
  exact stdlib_writePlaceDestV2_local_imm hv.1 rfl rfl

theorem caller (q : Query) (h : ValidEntryArgsV2 body_0 q) :
    WellFormedWithStubsV2 Spec.specs.stubs prog q ∧
    ¬ DivergesWithStubsV2 Spec.specs.stubs prog q ∧
    ∀ out, ReachesStubResultV2 Spec.specs.stubs prog q (.done out) →
      out = result q := by
  cases q with
  | mk args cm =>
    have hm : checkArgsMatchV2 args params = true := h.2.1
    let ⟨x, xs, hx, vx, rest⟩ := checkArgsMatchV2_cons_iff.mp hm
    have nil := checkArgsMatchV2_nil_iff.mp rest
    subst args xs
    let ⟨ptr, eq, _⟩ := (checkValV2_ref_sized_iff rfl rfl).mp vx
    have ref : refValidInMem (entryMemoryWithCaller cm) .shared handle x = .ok () := by
      have ok : refsValidInMemList (entryMemoryWithCaller cm) params [x] = true := h.2.2.1
      rw [eq] at ok ⊢
      dsimp only [params, refsValidInMemList, refsValidInMem] at ok
      cases he : refValidInMem (entryMemoryWithCaller cm) .shared handle (.ptr ptr) with
      | error _ => rw [he] at ok; cases ok
      | ok u => cases u; rfl
    refine StubRunsV2.verify (s := atPc cm 0 0
      [uninit, live x, .dead, .dead, .dead, .dead, uninit, uninit]) ?_
      (initStateV2_ok_of_admitted rfl rfl h)
    refine StubRunsV2.step (t := atPc cm 0 1
      [uninit, live x, uninit, .dead, .dead, .dead, uninit, uninit]) rfl rfl ?_
    refine StubRunsV2.step (t := atPc cm 0 2
      [uninit, live x, uninit, uninit, .dead, .dead, uninit, uninit]) rfl rfl ?_
    refine StubRunsV2.step (t := atPc cm 0 3
      [uninit, live x, uninit, uninit, uninit, .dead, uninit, uninit]) rfl rfl ?_
    refine StubRunsV2.step rfl ?_ (call x cm h)
    exact evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl ref)
      (stdlib_writePlaceDestV2_local_imm vx rfl rfl)

-- The token names allocation 2. Choose nonempty pages so a length-zero
-- or always-abort contract cannot discharge these examples.
private def exampleQuery (tag : UInt8) : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩]
    callerMem := ⟨[⟨1, 3, .shared, .init 2 :: List.replicate 23 (.init 0), true⟩,
      ⟨2, 0, .shared, [.init tag, .init 0, .init 0, .init 0], true⟩]⟩ }

theorem examples :
    result (exampleQuery 1) = .returned ⟨.bool true, (exampleQuery 1).callerMem⟩ ∧
    result (exampleQuery 2) = .returned ⟨.bool false, (exampleQuery 2).callerMem⟩ :=
  ⟨rfl, rfl⟩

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
    | tail _ n => cases n
  · intro g hg
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (hg)))))
  · intro e h
    cases h with
    | head => exact ⟨List.Mem.head _, fun h => by cases h⟩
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
        let ⟨_, terminates, done⟩ := caller q hq
        refine ⟨fun _ => terminates, ?_, ?_, ?_⟩
        · intro r mem ⟨o, ho, he⟩
          rw [done o ho] at he
          unfold result at he
          cases page : Spec.page q with
          | none => rw [page] at he; cases he
          | some t =>
            let ⟨id, n, b⟩ := t
            rw [page] at he
            injection he with hr hm
            subst r mem
            exact ⟨⟨rfl, hq.1, rfl, rfl, rfl⟩, rfl, id, n, b, page, rfl⟩
        · intro m ⟨o, ho, he⟩
          rw [done o ho] at he
          unfold result at he
          cases page : Spec.page q <;> rw [page] at he <;> cases he
        · intro m ⟨o, ho, he⟩
          rw [done o ho] at he
          unfold result at he
          cases page : Spec.page q with
          | none =>
            rw [page] at he
            cases he
            exact ⟨hq.1, rfl, rfl, page⟩
          | some _ => rw [page] at he; cases he
      · exact Or.inl ⟨rfl, Or.inl ⟨exampleQuery 1, ⟨rfl, rfl, rfl, rfl, rfl⟩,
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
        let ⟨v, hv, hpost⟩ := memory_witness q hq.1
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
