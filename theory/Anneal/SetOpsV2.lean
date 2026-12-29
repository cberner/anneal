-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.StructOpsV2

public section

namespace Anneal.SetOpsV2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.VecFrameV2
open Anneal.CallSummaryV2 Anneal.LoopInvV2 Anneal.VecBufV2 Anneal.VecOpsV2
open Anneal.StructOpsV2 Anneal.MirWp.V2Memory.Internal

/-!
# `BTreeSet` Operations on Sets of Integers (`Anneal.SetOpsV2`)

The model represents a `BTreeSet<T>` as a struct whose only field is the `Vec`
of its elements in increasing order. `setAt_of_refValid` turns a valid
reference to a set of integers into the `VecAtV2` of that `Vec`, and the lemmas
for `new`, `len`, `contains`, and `insert` start from it. As for `Vec`, none of
the operations faults.

`LocalAtV2` covers an element that the caller borrows from a local variable,
such as the argument of `contains` (`borrow_local`).
-/

/-! ## The representation of a set -/

/-- `t` is the translation of `BTreeSet<T>` for an integer `T`: a struct whose
only field is the `Vec` of the elements. For a captured type every condition
holds by `rfl`. -/
structure IsSetV2 (w : IntWidth) (s : Bool) (l : StructLayout) : Prop where
  layout : layoutOfTyV2 (.struct_ l [.vec (.int w s)]) = some ⟨24, 3⟩
  offsets : l.fieldOffsets = [0]
  pointee : (!isSupportedV2PointeeTy (.struct_ l [.vec (.int w s)]) &&
    !(isIteratorReceiverV2 (.struct_ l [.vec (.int w s)]) ||
      isOwnedDataTyV2 (.struct_ l [.vec (.int w s)]))) = false
  notString : Nat.beq l.id 8589934592 = false

/-- A set of bytes is no `String`, although both hold just a `Vec<u8>`. -/
theorem IsSetV2.noString {w : IntWidth} {s : Bool} {l : StructLayout}
    (h : IsSetV2 w s l) (m : MemoryState) (vs : List Val) :
    stringFieldsValidV2 m l [.vec (.int w s)] vs = true := by
  cases w <;> cases s <;> first
    | rfl
    | (unfold stringFieldsValidV2
       dsimp only
       rw [h.notString]
       rfl)

/-- A valid reference to a set is a valid reference to the `Vec` of its
elements. -/
theorem setAt_of_refValid {m : MemoryState} {r : Mutability} {w : IntWidth}
    {s : Bool} {l : StructLayout} {p : PtrVal} (hS : IsSetV2 w s l)
    (h : refValidInMem m r (.struct_ l [.vec (.int w s)]) (.ptr p) = .ok ()) :
    ∃ vm aid a, VecAtV2 m (Mutability.beq r .mut) w s p vm aid a := by
  let ⟨aid, a, vs, hAt⟩ := structAt_of_refValid h hS.layout rfl rfl
    (hNoString := hS.noString m)
  have hF := hAt.fields
  rw [hS.offsets] at hF
  let ⟨fl, v, vs', hvs, hL, hDec, hR⟩ := fields_cons hF
  have hL' := hL.symm.trans (layout_vec (.int w s))
  injection hL' with hL'
  subst hL'
  subst hvs
  let ⟨b, c, n, hv, hC, hB, hN, _⟩ := walk_vec hAt.walk
  subst hv
  dsimp only at hDec
  rw [List.drop_zero, list_take_take_le _ _ _ (Nat.le_refl 24)] at hDec
  refine ⟨⟨.int w s, b, c, n⟩, aid, a, hAt.id, hAt.acc, rfl, ?_, hC, hB,
    fun hE => ?_⟩
  · unfold loadIndirectV2
    rw [layout_vec]
    dsimp only
    rw [hAt.acc.read]
    exact hDec
  · have hV := hN aid hE
    rw [contains_self] at hV
    cases hV

/-- The single vector occupies the entire set. There is no place
for a service handle or a borrowed key in this layout. -/
private theorem IsSetV2.loans {w : IntWidth} {s : Bool} {l : StructLayout}
    (h : IsSetV2 w s l) (m : MemoryState) (v : Val) :
    keyBufferLoansV2 m (.struct_ l [.vec (.int w s)]) v = .ok [] := by
  have shape : l = ⟨l.id, 24, 3, [0]⟩ := by
    have lay := h.layout
    change layoutOfArrayV2 (.struct_ l [.vec (.int w s)]) = _ at lay
    unfold layoutOfArrayV2 at lay
    cases hs : structFieldSpansV2 l.size l.alignLog2 l.fieldOffsets
        [.vec (.int w s)] with
    | none => rw [hs] at lay; cases lay
    | some spans =>
      rw [hs] at lay
      dsimp only at lay
      cases hc : (Nat.blt l.size structSizeBound && Nat.ble l.alignLog2 29 &&
          Nat.beq (Nat.mod l.size (Nat.pow 2 l.alignLog2)) 0 &&
          natSpansPairwiseDisjoint spans) with
      | false => rw [hc] at lay; cases lay
      | true =>
        rw [hc] at lay
        have eq : LayoutData.mk l.size l.alignLog2 = ⟨24, 3⟩ :=
          Option.some.inj lay
        have size := congrArg LayoutData.size eq
        have align := congrArg LayoutData.alignLog2 eq
        dsimp only at size align
        rw [← size, ← align, ← h.offsets]
  rw [shape]
  have ordinary : isBufferViewV2 (.struct_ ⟨l.id, 24, 3, [0]⟩ [.vec (.int w s)]) =
      false := by
    unfold isBufferViewV2 isServiceBufferV2
    dsimp only
    cases Nat.ble l.id 4294967295 <;> rfl
  unfold keyBufferLoansV2
  rw [ordinary]
  rfl

/-- The converse: the `Vec` of the elements at `p` is a set at `p`. -/
theorem setRef_valid {m : MemoryState} {r : Mutability} {w : IntWidth}
    {s : Bool} {l : StructLayout} {p : PtrVal} {vm : VecModel} {aid : AllocId}
    {a : Allocation} (hS : IsSetV2 w s l)
    (h : VecAtV2 m (Mutability.beq r .mut) w s p vm aid a) :
    refValidInMem m r (.struct_ l [.vec (.int w s)]) (.ptr p) = .ok () := by
  have hW := vecWalk_ok s (vis := [aid])
    (heapRec := recOwnedValidAtV2 m (Mutability.beq r .mut)
      (m.allocations.length + 1)) h.buf (fun b hb =>
        contains_ne (fun hE => h.ne (by rw [hb, hE])))
  rw [refValidInMem_ptr_eq m r _ p rfl rfl]
  unfold refPtrBody
  refine stepF rfl ?_
  rw [hS.layout, h.id]
  dsimp only
  rw [h.acc.find]
  dsimp only
  have pointee : unsupportedSizedRefV2 (.struct_ l [.vec (.int w s)]) = false := by
    unfold unsupportedSizedRefV2
    rw [show isOwnedDataTyV2 (.struct_ l [.vec (.int w s)]) = true from rfl,
      Bool.or_true]
    exact Bool.and_false _
  refine stepF rfl (stepF pointee (stepF ?_ (stepF ?_ (stepF rfl ?_))))
  · rw [h.acc.live, h.acc.aligned]
    unfold isInBounds
    rw [ble_of_le h.acc.bounds]
    rfl
  · cases hM : Mutability.beq r .mut with
    | false => rfl
    | true => rw [h.acc.mutOk hM]; rfl
  · have hD : decodeValV2 profileV2TargetEndian
        (.struct_ l [.vec (.int w s)])
        ((a.bytes.drop p.offsetBytes.toNat).take 24) =
          .ok (some (.tuple [.vec vm.ptr vm.cap vm.len])) := by
      rw [decode_struct, hS.layout, hS.offsets]
      dsimp only
      rw [list_drop_take_len _ _ _ h.acc.bounds, iteF (!Nat.beq 24 24) rfl,
        decode_field, layout_vec]
      dsimp only
      rw [List.drop_zero, list_take_take_le _ _ _ (Nat.le_refl 24), h.decode]
      rfl
    rw [hD]
    dsimp only
    rw [hS.loans]
    refine valid_of_walk (vis' := visEnter vm.ptr [aid]) ?_
    change (if !stringFieldsValidV2 m l [.vec (.int w s)]
          [.vec vm.ptr vm.cap vm.len] then
        Except.error FaultKind.undefined
      else match recOwnedWalkV2 m (Mutability.beq r .mut)
          (recOwnedValidAtV2 m (Mutability.beq r .mut)
            (m.allocations.length + 1)) none [aid] (.vec (.int w s))
          (.vec vm.ptr vm.cap vm.len) with
        | .error k => Except.error k
        | .ok vis' => (Except.ok vis' : Except FaultKind (List AllocId))) = _
    rw [hS.noString, iteF (!true) rfl, hW]

/-- A set value that is returned or stored: its `Vec` has a valid buffer. -/
theorem setVal_ok {m : MemoryState} {w : IntWidth} {s : Bool}
    {l : StructLayout} {b : PtrVal} {cap len : UInt64}
    (h : IntBufV2 m true w b cap len) :
    checkValV2 (.tuple [.vec b cap len]) (.struct_ l [.vec (.int w s)]) =
        true ∧
      refsValidInMem m (.struct_ l [.vec (.int w s)])
        (.tuple [.vec b cap len]) = true ∧
      spansPairwiseDisjoint (valueAccessSpans m
        (.struct_ l [.vec (.int w s)]) (.tuple [.vec b cap len])) = true := by
  refine ⟨checkValV2_struct_iff.mpr ⟨_, rfl, checkValV2List_cons_iff.mpr
    ⟨_, [], rfl, checkValV2_vec_iff.mpr ⟨b, cap, len, rfl, h.width,
      Nat.le_of_ble_eq_true h.cap_lt⟩, rfl⟩⟩, ?_, ?_⟩
  · change (refsValidInMem m (.vec (.int w s)) (.vec b cap len) && true) =
      true
    rw [refsValid_vec s h]
    rfl
  · have hS := spans_vec (m := m) w s b cap len
    change spansPairwiseDisjoint
      (ownedBufAccessSpansWithMut true (.int w s) b cap ++ []) = true
    rw [List.append_nil]
    exact hS

/-! ## Operations -/

theorem exec_set (m : MemoryState) (op : BTreeSetOp)
    (args : List (MirTy × Val)) (ty : MirTy) :
    execCoreCallOpWithMemOutcome m (.btreeSet op) args ty =
      execBTreeSetOpOutcome m op args ty := rfl

theorem isSet_ty {w : IntWidth} {s : Bool} {l : StructLayout}
    (hS : IsSetV2 w s l) :
    isBTreeSetTyV2 (.int w s) (.struct_ l [.vec (.int w s)]) = true := by
  change (MirTy.beq (.int w s) (.int w s) &&
    natListBeq l.fieldOffsets [0]) = true
  rw [hS.offsets, tyBeq]
  rfl

/-- The search visits elements until it finds the place of `x`. -/
theorem searchSet_ok (m : MemoryState) {w : IntWidth} {s : Bool} {x : Val}
    (hX : checkValV2 x (.int w s) = true) :
    ∀ (es : List Val) (idx : Nat),
      (∀ e, e ∈ es → checkValV2 e (.int w s) = true) →
      ∃ i b, searchSetV2 m (.int w s) x idx es = .ok (i, b) ∧
        i ≤ idx + es.length
  | [], idx, _ => ⟨idx, false, rfl, Nat.le_refl _⟩
  | e :: es, idx, h => by
    let ⟨o, hO⟩ := cmp_int m hX (h e (.head _))
    change ∃ i b, (match structCmpV2 m (.int w s) x e with
      | .error k => Except.error k
      | .ok .greater => searchSetV2 m (.int w s) x (idx + 1) es
      | .ok .equal => Except.ok (idx, true)
      | .ok .less => Except.ok (idx, false)) = _ ∧ _
    rw [hO]
    cases o with
    | less => exact ⟨idx, false, rfl, Nat.le_add_right _ _⟩
    | equal => exact ⟨idx, true, rfl, Nat.le_add_right _ _⟩
    | greater =>
      let ⟨i, b, hR, hLe⟩ := searchSet_ok m hX es (idx + 1)
        (fun e' he => h e' (.tail _ he))
      refine ⟨i, b, hR, Nat.le_trans hLe (Nat.le_of_eq ?_)⟩
      rw [Nat.add_assoc, Nat.add_comm 1]
      rfl

/-- `BTreeSet::new` returns an empty set and allocates nothing. -/
theorem setNew_int (m : MemoryState) {w : IntWidth} {s : Bool}
    {l : StructLayout} (hS : IsSetV2 w s l) :
    ∃ b, execCoreCallOpWithMemOutcome m (.btreeSet (.new (.int w s))) []
      (.struct_ l [.vec (.int w s)]) = .ok (.tuple [.vec b 0 0]) m ∧
      IntBufV2 m true w b 0 0 := by
  refine ⟨_, ?_, dangling_buf m w⟩
  rw [exec_set]
  change (if (!isBTreeSetTyV2 (.int w s) (.struct_ l [.vec (.int w s)])) = true
    then CoreCallOutcome.fault .unsupported
    else match evalVecNew (.int w s) with
      | .error k => .fault k
      | .ok v => .ok (.tuple [v]) m) = _
  rw [isSet_ty hS, iteF (!true) rfl]
  unfold evalVecNew
  rw [iteF (!isOwnedDataTyV2 (.int w s)) rfl, layout_int]

theorem setLen_int {m : MemoryState} {w : IntWidth} {s : Bool} {p : PtrVal}
    {l : StructLayout} {vm : VecModel} {aid : AllocId} {a : Allocation}
    (hS : IsSetV2 w s l) (h : VecAtV2 m false w s p vm aid a) :
    execCoreCallOpWithMemOutcome m (.btreeSet (.len (.int w s)))
      [(.ref .shared (.struct_ l [.vec (.int w s)]), .ptr p)]
      (.int .isize false) = .ok (usizeScalarVal vm.len.toNat) m := by
  rw [exec_set]
  change (if (!isBTreeSetTyV2 (.int w s) (.struct_ l [.vec (.int w s)]) ||
      !MirTy.beq (.int .isize false) (.int .isize false)) = true
    then CoreCallOutcome.fault .unsupported
    else match evalVecLen m (.int w s) p with
      | .error k => .fault k
      | .ok v => .ok v m) = _
  rw [isSet_ty hS, tyBeq, iteF (!true || !true) rfl]
  unfold evalVecLen
  rw [h.read]

/-- An integer behind a valid reference can be read. -/
theorem readRef_int {m : MemoryState} {w : IntWidth} {s : Bool} {p : PtrVal}
    (h : refValidInMem m .shared (.int w s) (.ptr p) = .ok ()) :
    ∃ x, readOwnedRefV2 m (.int w s) p = .ok x ∧
      checkValV2 x (.int w s) = true := by
  have hR := h
  rw [refValidInMem_ptr_eq m .shared _ p rfl rfl] at hR
  unfold refPtrBody at hR
  rw [iteF _ (show isCursorOption (.int w s) = false from rfl),
    iteF _ (show isKeyEnumReceiverV2 (.int w s) = false from rfl)] at hR
  let ⟨_, hR⟩ := of_err_ite hR
  rw [layout_int] at hR
  dsimp only at hR
  have hPos : Nat.blt 0 (intLayout w).size = true := by cases w <;> rfl
  unfold readOwnedRefV2
  rw [iteF (isUnsizedTy (.int w s) || !isOwnedDataTyV2 (.int w s)) rfl, h]
  dsimp only
  cases hP : p.allocId with
  | none =>
    rw [hP] at hR
    dsimp only at hR
    rw [hPos, Bool.or_true] at hR
    cases hR
  | some aid =>
    rw [hP] at hR
    dsimp only at hR
    cases hF : findAllocation aid m.allocations with
    | none => rw [hF] at hR; cases hR
    | some a =>
      rw [hF] at hR
      dsimp only at hR
      let ⟨hG, hR⟩ := of_err_ite hR
      let ⟨_, hR⟩ := of_err_ite hR
      rw [show tyContainsUnsafeCellOrAtomic (.int w s) = false from rfl,
        iteF false rfl] at hR
      let ⟨hG1, hAl⟩ := or_false_of hG
      let ⟨hLv, hBd⟩ := or_false_of hG1
      have hAcc : AccV2 m false aid p.offsetBytes.toNat (intLayout w).size
          (intLayout w).alignLog2 a :=
        ⟨hF, not_false_true hLv, fun hM => (by cases hM),
          Nat.le_of_ble_eq_true (not_false_true hBd), not_false_true hAl⟩
      dsimp only
      unfold loadIndirectV2
      rw [layout_int]
      dsimp only
      rw [hAcc.read]
      dsimp only
      cases hD : decodeValV2 profileV2TargetEndian (.int w s)
          ((a.bytes.drop p.offsetBytes.toNat).take (intLayout w).size) with
      | error k => rw [hD] at hR; cases hR
      | ok o =>
        cases o with
        | none => rw [hD] at hR; cases hR
        | some x =>
          refine ⟨x, rfl, ?_⟩
          exact decodeInt_check (by
            rw [← intSize w]
            exact list_drop_take_len _ _ _ hAcc.bounds) hD

theorem setContains_int {m : MemoryState} {w : IntWidth} {s : Bool}
    {p xp : PtrVal} {l : StructLayout} {vm : VecModel} {aid : AllocId}
    {a : Allocation} (hS : IsSetV2 w s l)
    (h : VecAtV2 m false w s p vm aid a)
    (hX : refValidInMem m .shared (.int w s) (.ptr xp) = .ok ()) :
    ∃ b, execCoreCallOpWithMemOutcome m (.btreeSet (.contains (.int w s)))
      [(.ref .shared (.struct_ l [.vec (.int w s)]), .ptr p),
       (.ref .shared (.int w s), .ptr xp)] .bool = .ok (.bool b) m := by
  let ⟨x, hRd, hC⟩ := readRef_int hX
  let ⟨es, hE, _, hAll⟩ := h.buf.elems s
  let ⟨i, b, hF, _⟩ := searchSet_ok m hC es 0 hAll
  refine ⟨b, ?_⟩
  rw [exec_set]
  change (if (!isBTreeSetTyV2 (.int w s) (.struct_ l [.vec (.int w s)]) ||
      !MirTy.beq (.int w s) (.int w s) || !MirTy.beq .bool .bool) = true
    then CoreCallOutcome.fault .unsupported
    else match evalBTreeSetContains m (.int w s) p xp with
      | .error k => .fault k
      | .ok v => .ok v m) = _
  rw [isSet_ty hS, tyBeq, tyBeq, iteF (!true || !true || !true) rfl]
  unfold evalBTreeSetContains
  rw [h.read, hRd]
  dsimp only
  rw [hE]
  dsimp only
  rw [hF]

/-- `BTreeSet::insert` panics only if the set has to grow and cannot.
Otherwise the reference still refers to a set, with at most one more
element. -/
theorem setInsert_int {m : MemoryState} {w : IntWidth} {s : Bool}
    {p : PtrVal} {l : StructLayout} {vm : VecModel} {aid : AllocId}
    {a : Allocation} (hS : IsSetV2 w s l)
    (h : VecAtV2 m true w s p vm aid a) (hF : FreshV2 m) {x : Val}
    (hX : checkValV2 x (.int w s) = true) :
    execCoreCallOpWithMemOutcome m (.btreeSet (.insert (.int w s)))
      [(.ref .mut (.struct_ l [.vec (.int w s)]), .ptr p), (.int w s, x)]
      .bool = .panicked ∨
    ∃ b m', execCoreCallOpWithMemOutcome m (.btreeSet (.insert (.int w s)))
      [(.ref .mut (.struct_ l [.vec (.int w s)]), .ptr p), (.int w s, x)]
      .bool = .ok (.bool b) m' ∧
      VecStepV2 m m' w s p vm aid
        (if b = true then vm.len.toNat + 1 else vm.len.toNat) := by
  let ⟨es, hE, hLen, hAll⟩ := h.buf.elems s
  let ⟨i, b, hFind, _⟩ := searchSet_ok m hX es 0 hAll
  have hEx : execCoreCallOpWithMemOutcome m (.btreeSet (.insert (.int w s)))
      [(.ref .mut (.struct_ l [.vec (.int w s)]), .ptr p), (.int w s, x)]
      .bool = evalBTreeSetInsertOutcome m (.int w s) p x := by
    rw [exec_set]
    change (if (!isBTreeSetTyV2 (.int w s) (.struct_ l [.vec (.int w s)]) ||
        !MirTy.beq (.int w s) (.int w s) || !MirTy.beq .bool .bool) = true
      then CoreCallOutcome.fault .unsupported else _) = _
    rw [isSet_ty hS, tyBeq, tyBeq, iteF (!true || !true || !true) rfl]
  rw [hEx]
  unfold evalBTreeSetInsertOutcome
  rw [h.read]
  dsimp only
  rw [hE]
  dsimp only
  rw [hFind]
  cases b with
  | true => exact .inr ⟨false, m, rfl, step_same h⟩
  | false =>
    dsimp only
    cases evalVecInsert_int h hF (UInt64.ofNat i) hX with
    | inl hP => rw [hP]; exact .inl rfl
    | inr hO =>
      let ⟨m', hO, hStep⟩ := hO
      rw [hO]
      exact .inr ⟨true, m', rfl, hStep⟩

/-! ## Borrowed locals -/

/-- `m'` is `m` after a local moved to memory because it was borrowed: `a` is
its new allocation, which holds the bytes `E` of its value. -/
structure LocalAtV2 (m m' : MemoryState) (lay : LayoutData)
    (E : List AllocByte) (a : Allocation) : Prop where
  acc : AccV2 m' true m.nextAllocId 0 lay.size lay.alignLog2 a
  bytes : a.bytes = E
  next : m'.nextAllocId = m.nextAllocId + 1
  fresh : FreshV2 m'
  framed : FramedV2 (fun _ => False) m m'

/-- `&x` or `&mut x` of a local `x` that is not in memory yet. -/
theorem borrow_local {m : MemoryState} {r : Mutability} {ty : MirTy} {v : Val}
    {lay : LayoutData} {E : List AllocByte} (hF : FreshV2 m)
    (hLay : layoutOfTyV2 ty = some lay)
    (hEnc : encodeValV2 profileV2TargetEndian ty v = .ok E)
    (hLen : E.length = lay.size) (hPos : lay.size ≠ 0) :
    ∃ m' a, LocalAtV2 m m' lay E a ∧
      (refValidInMem m' r ty (.ptr ⟨some m.nextAllocId, 0, .isize⟩) = .ok () →
        ∀ {bl : List MirTy} {l l' : List LocalSlot} {lid : LocalId}
          {vt : List VTableDesc},
          Trusted.MirSemantics.getElem? bl lid = some ty →
          Trusted.MirSemantics.getElem? l lid =
            some (.immediate (some v)) →
          Trusted.MirSemantics.setElem? l lid
            (.indirect ⟨m.nextAllocId, 0⟩) = some l' →
          evalRvalueV2 bl l m (.ref r ty) (.ref r ⟨lid, []⟩) vt =
            .ok (.ptr ⟨some m.nextAllocId, 0, .isize⟩, l', m')) := by
  have hAcc := allocMem_acc hF lay.size lay.alignLog2
  let ⟨m', hW⟩ := hAcc.write hLen
  let ⟨hNext, hFr, hFresh, _, hFind⟩ := writeBytes_inv hW
  let ⟨a1, hF1, _, _, _, _, hF2⟩ := hFind (natBeq_false (by
    rw [hLen]; exact hPos))
  have hA1 := hF1.symm.trans hAcc.find
  injection hA1 with hA1
  subst hA1
  have hBytes : ([] ++ E ++ (List.replicate lay.size AllocByte.uninit).drop
      (0 + E.length)) = E := by
    rw [Nat.zero_add, List.nil_append, hLen,
      show (List.replicate lay.size AllocByte.uninit).drop lay.size = [] from
        List.drop_eq_nil_of_le (Nat.le_of_eq List.length_replicate),
      List.append_nil]
  dsimp only at hF2
  rw [List.take_zero, hBytes] at hF2
  refine ⟨m', _, ⟨⟨hF2, rfl, fun _ => rfl, ?_, hAcc.aligned⟩, rfl, hNext,
    hFresh (allocMem_fresh hF), ?_⟩,
    fun hV {bl l l' lid vt} hTy hSlot hSet => ?_⟩
  · rw [Nat.zero_add]
    exact Nat.le_of_eq hLen.symm
  · intro id b hb hNot
    refine hFr id b (allocMem_framed id b hb hNot) (fun hE => ?_)
    rw [hE] at hb
    exact Nat.lt_irrefl _ (hF _ b hb)
  · unfold evalRvalueV2 evalRefRvalueV2
    dsimp only
    unfold promoteLocalToMemory allocateStack MemoryState.reserveAllocId
    rw [hTy, hSlot]
    dsimp only
    rw [hLay]
    dsimp only
    unfold storeIndirectV2
    rw [hLay]
    dsimp only
    rw [hEnc]
    dsimp only
    rw [show writeBytes _ _ _ E = .ok m' from hW]
    dsimp only
    rw [hSet]
    dsimp only
    rw [tyBeq, iteF (!true) rfl,
      show UInt64.ofNat 0 = (0 : UInt64) from rfl, hV]

/-- A reference to a borrowed integer local is valid. -/
theorem LocalAtV2.refValid_int {m m' : MemoryState} {w : IntWidth} {s : Bool}
    {E : List AllocByte} {a : Allocation} (r : Mutability)
    (h : LocalAtV2 m m' (intLayout w) E a) (hLen : E.length = w.byteSize)
    (hI : isSliceAllInit E = true) :
    refValidInMem m' r (.int w s) (.ptr ⟨some m.nextAllocId, 0, .isize⟩) =
      .ok () := by
  let ⟨bits, hD, _⟩ := decode_int (s := s) hLen hI
  rw [refValidInMem_ptr_eq m' r _ _ rfl rfl]
  unfold refPtrBody
  refine stepF rfl ?_
  rw [layout_int]
  dsimp only
  rw [h.acc.find]
  dsimp only
  refine stepF rfl (stepF rfl (stepF ?_ (stepF ?_ (stepF rfl ?_))))
  · rw [h.acc.live, show isAligned a (UInt64.toNat 0) _ = true from
      h.acc.aligned]
    unfold isInBounds
    rw [show Nat.ble (UInt64.toNat 0 + (intLayout w).size) a.bytes.length =
      true from ble_of_le h.acc.bounds]
    rfl
  · rw [h.acc.mutOk rfl]
    exact Bool.and_false _
  · rw [show (a.bytes.drop (UInt64.toNat 0)).take (intLayout w).size = E from by
      rw [h.bytes, intSize, ← hLen]
      have hT := list_take_append_len E [] E.length rfl
      rw [List.append_nil] at hT
      exact hT, hD]
    rfl

end Anneal.SetOpsV2

end
