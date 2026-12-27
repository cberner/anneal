-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbShared
public import Anneal.MirWp.V2Memory.Refs
public import Trusted.MirSemantics

@[expose] public section

/-!
Entry and exit rules for a single shared pointer with the default
type facts. Memory tags for embedded pointers are preserved. The
field read does not follow any such pointers.
-/

namespace Anneal.MirWp.SharedBorrow

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

abbrev argument (aid : AllocId) (off : UInt64) : Val :=
  .ptr ⟨some aid, off, .isize⟩

noncomputable abbrev base (cm : CallerMemory) : StateTb :=
  { frames := [], nextFrameId := 1, nextTag := 1, tbState := ⟨[], []⟩, memTags := [],
    allocRootTags := [], callerMem := cm, mem := entryMemoryWithCaller cm }

theorem beginFrame {st : MiriTbState} (empty : st.frames = []) :
    miriBeginFrame st 1 = .ok (entered st.allocTrees) := by
  cases st with
  | mk frames trees =>
    change frames = [] at empty
    subst frames
    rfl

noncomputable abbrev rooted (cm : CallerMemory) :=
  tbRegisterMissingAllocs (base cm) (entryMemoryWithCaller cm).allocations

noncomputable abbrev seed [TargetLayoutProfile] [ByteOrder] (cm : CallerMemory) (ty : MirTy) (v : Val) :=
  { rooted cm with
    nextFrameId := 2
    tbState := entered (rooted cm).tbState.allocTrees
    memTags := tbSeedEntryMemTags (rooted cm).allocRootTags (entryMemoryWithCaller cm)
      [.ref .shared ty] [v] [] [] }

theorem rooted_preserves (cm : CallerMemory) :
    (rooted cm).mem = entryMemoryWithCaller cm ∧ (rooted cm).callerMem = cm ∧
    (rooted cm).tbState.frames = [] :=
  register_preserves (base cm) (entryMemoryWithCaller cm).allocations

theorem retag [TargetLayoutProfile] [ByteOrder] {cm : CallerMemory} {ty : MirTy}
    {aid : AllocId} {a : Allocation} {off : UInt64} {size : Nat}
    (sz : tbPointeeSize ty none none = some size)
    (find : findAllocation aid cm.allocations = some a) (live : a.live = true)
    (pos : 0 < size) (bound : off.toNat + size ≤ a.bytes.length) :
    let arg := argument aid off
    let st := seed cm ty arg
    ∃ r c s, tbRetagParamsLoop { localFacts := [] } st (some 1) 1 [.ref .shared ty] [arg]
        [tbStampValFromRoots st.allocRootTags arg] [] =
        .ok (s, [.ptrTag (some c)]) ∧
      Shared s.tbState aid r c off.toNat size a.bytes.length ∧
      s.mem = entryMemoryWithCaller cm ∧ s.callerMem = cm := by
  let st := seed cm ty (argument aid off)
  let ⟨r, tag, lt, tree⟩ := register (st := base cm) (aid := aid) rfl find
  let ⟨mem, caller, _⟩ := rooted_preserves cm
  have hf : findAllocation aid st.mem.allocations = some a := by
    change findAllocation aid (rooted cm).mem.allocations = _
    rw [mem]
    exact find
  let ⟨new, run, shared⟩ := reborrow (m := st.mem) lt pos bound hf live tree
  let c := st.nextTag
  let s := { st with nextTag := c + 1, tbState := new }
  have stamp : tbStampValFromRoots st.allocRootTags (argument aid off) =
      .ptrTag (some r) := congrArg TbTagVal.ptrTag tag
  have re : tbReborrowOnePtr st (some 1) .fnEntry true .shared false
      ⟨some aid, off, .isize⟩ (.ptrTag (some r)) { isFreeze := true } size = .ok (s, .ptrTag (some c)) := by
    change (match miriReborrowTagRanged st.mem st.tbState (some 1) aid c r
        .shared false .fnEntry true { isFreeze := true } off.toNat size with
      | .err _ _ => Except.error FaultKind.undefined
      | .ok (tb, actual) =>
        let nxt := if Nat.beq actual c then c + 1 else c
        .ok ({st with tbState := tb, nextTag := nxt}, TbTagVal.ptrTag (some actual))) = _
    change miriReborrowTagRanged st.mem st.tbState (some 1) aid c r
      .shared false .fnEntry true { isFreeze := true } off.toNat size = .ok (new, c) at run
    rw [run]
    dsimp only
    rw [ifTrue (nat_beq_refl c)]
  have child : tbReborrowVal st (some 1) .fnEntry true (.ref .shared ty)
      (argument aid off) (.ptrTag (some r)) { isFreeze := true } none [] [] = .ok (s, .ptrTag (some c)) := by
    change (match tbPointeeSize ty none none with
      | none => Except.error FaultKind.unsupported
      | some n => tbReborrowOnePtr st (some 1) .fnEntry true .shared false
          ⟨some aid, off, .isize⟩ (.ptrTag (some r)) { isFreeze := true } n) = _
    rw [sz]
    exact re
  refine ⟨r, c, s, ?_, shared, mem, caller⟩
  change tbRetagParamsLoop { localFacts := [] } st (some 1) 1 [.ref .shared ty] [argument aid off]
    [tbStampValFromRoots st.allocRootTags (argument aid off)] [] = _
  rw [stamp]
  change (match tbReborrowVal st (some 1) .fnEntry true (.ref .shared ty)
      (argument aid off) (.ptrTag (some r)) { isFreeze := true } none [] [] with
    | .error k => Except.error k
    | .ok (st', tv) => .ok (st', [tv])) = _
  rw [child]

theorem access {st : StateTb} {aid r c off size total start width : Nat}
    (h : Shared st.tbState aid r c off size total)
    (left : off ≤ start) (pos : 0 < width) (right : start + width ≤ off + size) :
    ∃ tb, tbAccessMem st (some aid) (some c) start width .read = .ok {st with tbState := tb} ∧
      Protected tb aid r c := by
  let ⟨tb, ok, ready⟩ := read_field h left pos right
  refine ⟨tb, ?_, ready⟩
  unfold tbAccessMem
  dsimp only
  rw [ok]

end Anneal.MirWp.SharedBorrow

/-! Recover decoded fields from a validated shared Tree Borrows struct. -/

namespace Anneal.MirWp.SharedBorrow

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp.V2Memory.Internal

theorem field_bytes [TargetLayoutProfile] {order : TargetEndian} {bs : List AllocByte}
    {offsets : List Nat} {tys : List MirTy} {vs : List Val} {ty : MirTy} {lay : LayoutData}
    {ix off : Nat}
    (decode : decodeStructFieldsV2 order bs offsets tys = .ok (some vs))
    (offset : Trusted.MirSemantics.getElem? offsets ix = some off)
    (field : Trusted.MirSemantics.getElem? tys ix = some ty)
    (layout : layoutOfTyV2 ty = some lay) :
    ∃ v, Trusted.MirSemantics.getElem? vs ix = some v ∧
      decodeValV2 order ty ((bs.drop off).take lay.size) = .ok (some v) := by
  induction ix generalizing offsets tys vs with
  | zero =>
    cases offsets with
    | nil => cases offset
    | cons o os =>
      cases tys with
      | nil => cases field
      | cons t ts =>
        injection offset with e
        injection field with f
        subst o t
        rw [decodeStructFieldsV2, layout] at decode
        dsimp only at decode
        cases h : decodeValV2 order ty ((bs.drop off).take lay.size) with
        | error _ => rw [h] at decode; cases decode
        | ok v =>
          rw [h] at decode
          cases tail : decodeStructFieldsV2 order bs os ts with
          | error _ => rw [tail] at decode; cases decode
          | ok rest =>
            rw [tail] at decode
            cases v with
            | none => cases decode
            | some v =>
              cases rest with
              | none => cases decode
              | some rest =>
                cases decode
                exact ⟨v, rfl, rfl⟩
  | succ i ih =>
    cases offsets with
    | nil => cases offset
    | cons o os =>
      cases tys with
      | nil => cases field
      | cons t ts =>
        rw [decodeStructFieldsV2] at decode
        cases l : layoutOfTyV2 t with
        | none => rw [l] at decode; cases decode
        | some desc =>
          rw [l] at decode
          dsimp only at decode
          cases h : decodeValV2 order t ((bs.drop o).take desc.size) with
          | error _ => rw [h] at decode; cases decode
          | ok v =>
            rw [h] at decode
            cases tail : decodeStructFieldsV2 order bs os ts with
            | error _ => rw [tail] at decode; cases decode
            | ok rest =>
              rw [tail] at decode
              cases v with
              | none => cases decode
              | some v =>
                cases rest with
                | none => cases decode
                | some rest =>
                  cases decode
                  exact ih tail offset field

structure InMemory (m : MemoryState) (aid off size align : Nat) (a : Allocation) : Prop where
  find : findAllocation aid m.allocations = some a
  live : a.live = true
  bound : off + size ≤ a.bytes.length
  aligned : isAligned a off align = true

theorem checked {m : MemoryState} {aid off size align : Nat} {a : Allocation}
    (h : checkRefAllocTb m aid off size (some align) .shared = .ok a) :
    InMemory m aid off size align a := by
  unfold checkRefAllocTb at h
  cases e : findAllocation aid m.allocations with
  | none => rw [e] at h; cases h
  | some b =>
    rw [e] at h
    cases live : b.live <;> cases bound : isInBounds b off size <;>
      cases aligned : isAligned b off align <;>
      dsimp only at h <;> rw [live, bound, aligned] at h <;> cases h
    exact ⟨e, live, Nat.le_of_ble_eq_true bound, aligned⟩

theorem subfield {bs : List AllocByte} {base size off width : Nat} (bound : off + width ≤ size) :
    ((((bs.drop base).take size).drop off).take width) = (bs.drop (base + off)).take width := by
  have le : width ≤ size - off := by
    exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact bound)
  rw [list_take_drop, list_take_take_le _ _ _ le, list_drop_drop]

structure PlainStruct [TargetLayoutProfile] (lay : StructLayout) (fs : List MirTy) (dl : LayoutData) : Prop where
  layout : layoutOfTyV2 (.struct_ lay fs) = some dl
  tbOnly : isTbOnlyPointeeTy .shared (.struct_ lay fs) = true
  unsupported : isSupportedV2PointeeTy (.struct_ lay fs) = false
  plain : isOwnedDataTyV2 (.struct_ lay fs) = false
  ordinary : (isTxnRef (.ref .shared (.struct_ lay fs)) ||
    isServiceArcRef (.ref .shared (.struct_ lay fs))) = false
  frozen : tyContainsUnsafeCellOrAtomic (.struct_ lay fs) = false
  positive : 0 < dl.size

theorem fields [TargetLayoutProfile] [ByteOrder] {m : MemoryState} {l : StructLayout} {fs : List MirTy}
    {dl : LayoutData} {p : PtrVal}
    (shape : PlainStruct l fs dl)
    (h : refValidInMemTb m .shared (.struct_ l fs) (.ptr p) { isFreeze := true } none [] = .ok ()) :
    ∃ aid a vs, p.allocId = some aid ∧ InMemory m aid p.offsetBytes.toNat dl.size dl.alignLog2 a ∧
      decodeStructFieldsV2 profileV2TargetEndian ((a.bytes.drop p.offsetBytes.toNat).take dl.size)
        l.fieldOffsets fs = .ok (some vs) := by
  unfold refValidInMemTb at h
  dsimp only at h
  rw [shape.ordinary, shape.unsupported, shape.plain, shape.tbOnly, shape.layout,
    shape.frozen] at h
  change (match p.allocId with
    | none => if Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 dl.size ||
          !Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 dl.alignLog2)) 0 then
          Except.error FaultKind.undefined
        else tbDecodeOwnedValid m false [] (.struct_ l fs) []
    | some aid => match checkRefAllocTb m aid p.offsetBytes.toNat dl.size (some dl.alignLog2)
        .shared with
      | .error k => .error k
      | .ok a => tbDecodeOwnedValid m false [aid] (.struct_ l fs)
          ((a.bytes.drop p.offsetBytes.toNat).take dl.size)) = .ok () at h
  cases hp : p.allocId with
  | none =>
    rw [hp] at h
    have test : (Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 dl.size ||
        !Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 dl.alignLog2)) 0) = true := by
      rw [nat_blt_true shape.positive]
      cases Nat.beq p.offsetBytes.toNat 0 <;> rfl
    dsimp only at h
    rw [test] at h
    cases h
  | some aid =>
    rw [hp] at h
    dsimp only at h
    cases ha : checkRefAllocTb m aid p.offsetBytes.toNat dl.size (some dl.alignLog2) .shared with
    | error _ => rw [ha] at h; cases h
    | ok a =>
      rw [ha] at h
      have ready := checked ha
      let bs := (a.bytes.drop p.offsetBytes.toNat).take dl.size
      change tbDecodeOwnedValid m false [aid] (.struct_ l fs) bs = .ok () at h
      unfold tbDecodeOwnedValid at h
      -- Reduce only the struct case to avoid a function equality for
      -- the full recursive decoder.
      have decode : decodeValV2 profileV2TargetEndian (.struct_ l fs) bs =
          (match layoutOfTyV2 (.struct_ l fs) with
          | none => Except.error FaultKind.unsupported
          | some lay =>
            if !Nat.beq bs.length lay.size then .error .unsupported
            else match decodeStructFieldsV2 profileV2TargetEndian bs l.fieldOffsets fs with
              | .error k => .error k
              | .ok none => .ok none
              | .ok (some vs) => .ok (some (Val.tuple vs))) := rfl
      rw [decode, shape.layout] at h
      dsimp only at h
      have len : Nat.beq bs.length dl.size = true := by
        unfold bs
        rw [list_drop_take_len _ _ _ ready.bound, nat_beq_refl]
      rw [len] at h
      cases d : decodeStructFieldsV2 profileV2TargetEndian bs l.fieldOffsets fs with
      | error _ => rw [d] at h; cases h
      | ok vs =>
        rw [d] at h
        cases vs with
        | none => cases h
        | some vs => exact ⟨aid, a, vs, rfl, ready, d⟩

end Anneal.MirWp.SharedBorrow

/-! A completed Tree Borrows execution determines the unique result. -/

namespace Anneal.MirWp.SharedBorrow

open Trusted.MirAst Trusted.MirSemantics

variable [ByteOrder] [TargetLayoutProfile] {p : Program} {tm : TbProgramMeta}

inductive Run (p : Program) (tm : TbProgramMeta) (out : TerminalOut) :
    StateTb → Nat → Prop where
  | done {s : StateTb} : evalStepTbWith p tm 0 s = .done out → Run p tm out s 1
  | step {s s' : StateTb} {n : Nat} :
      evalStepTbWith p tm 0 s = .step s' → Run p tm out s' n → Run p tm out s (n + 1)

variable {s t : StateTb} {out : TerminalOut} {n : Nat}

private theorem only {res : StepResult StateTb TerminalOut} (step : StepTbWith p tm s res) :
    evalStepTbWith p tm 0 s = res := by
  let ⟨c, valid, h⟩ := step
  change c = 0 at valid
  subst c
  exact h

private theorem Run.advance (run : Run p tm out s n) (h : StepTbWith p tm s (.step t)) :
    ∃ k, k < n ∧ Run p tm out t k := by
  have eq := only h
  cases run with
  | done e => rw [e] at eq; cases eq
  | step e tail =>
    rw [e] at eq
    cases eq
    exact ⟨_, Nat.lt_succ_self _, tail⟩

private theorem Run.reachable (h : ReachesTbWith p tm s t) (run : Run p tm out s n) :
    ∃ k, Run p tm out t k := by
  induction h generalizing n with
  | refl => exact ⟨n, run⟩
  | tail _ step ih =>
    let ⟨_, prior⟩ := ih run
    let ⟨_, _, next⟩ := prior.advance step
    exact ⟨_, next⟩

private theorem Run.arrives (run : Run p tm out s n) :
    ∃ t, ReachesTbWith p tm s t ∧ StepTbWith p tm t (.done out) := by
  have trans {x y z : StateTb} (h : ReachesTbWith p tm x y) (g : ReachesTbWith p tm y z) :
      ReachesTbWith p tm x z := by
    induction g with
    | refl => exact h
    | tail _ e ih => exact .tail ih e
  induction run with
  | done h => exact ⟨_, .refl _, 0, rfl, h⟩
  | step h _ ih =>
    let ⟨_, tail, last⟩ := ih
    exact ⟨_, trans (.tail (.refl _) ⟨0, rfl, h⟩) tail, last⟩

private theorem Run.finite (run : Run p tm out s n) (trace : Nat → StateTb)
    (starts : trace 0 = s)
    (steps : ∀ j, StepTbWith p tm (trace j) (.step (trace (j + 1)))) : False := by
  induction run generalizing trace with
  | done h =>
    have eq := only (steps 0)
    rw [starts, h] at eq
    cases eq
  | step h _ ih =>
    have eq := only (steps 0)
    rw [starts, h] at eq
    injection eq with next
    exact ih (fun j => trace (j + 1)) next.symm (fun j => steps (j + 1))

theorem Run.exact_result {q : Query} (init : initStateTbWith p tm q = .ok s)
    (run : Run p tm out s n) :
    WellFormedTbWith p tm q ∧ ¬ DivergesTbWith p tm q ∧
      ∀ o, BehaviorTbWith p tm q o ↔ o = out := by
  refine ⟨⟨⟨s, init, fun _ _ => ⟨0, rfl⟩⟩, ?_⟩, ?_, ?_⟩
  · intro k fault
    unfold ReachesResultTbWith at fault
    rw [init] at fault
    let ⟨_, reaches, bad⟩ := fault
    let ⟨_, here⟩ := run.reachable reaches
    have eq := only bad
    cases here with
    | done e => rw [e] at eq; cases eq
    | step e _ => rw [e] at eq; cases eq
  · intro div
    let ⟨_, atStart, trace, eq, steps⟩ := div
    rw [init] at atStart
    cases atStart
    exact run.finite trace eq steps
  · intro o
    unfold BehaviorTbWith ReachesResultTbWith
    rw [init]
    constructor
    · intro result
      let ⟨_, reaches, last⟩ := result
      let ⟨_, here⟩ := run.reachable reaches
      have eq := only last
      cases here with
      | done e => rw [e] at eq; injection eq with e'; exact e'.symm
      | step e _ => rw [e] at eq; cases eq
    · intro eq
      subst o
      exact run.arrives

end Anneal.MirWp.SharedBorrow
