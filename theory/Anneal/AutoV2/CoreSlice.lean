-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.CoreRange
public import Anneal.AutoV2.CoreVec
public import Anneal.AutoV2.MutSpans
public import Anneal.AutoV2.Stmt

public section

/-!
# Iterating over slices of integers (`Anneal.AutoV2.CoreSlice`)

The state of `slice::Iter` and `slice::IterMut` is the part of the slice that is
left. A `for` loop keeps it in a local, and `next` splits off the first element.
The part that is left stays a valid slice (`SliceTo.next`).
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The state of an iterator over one slice of integers. -/
@[expose] noncomputable def asCursor (ty : MirTy) :
    Option (Mutability × IntWidth × Bool) :=
  match asStruct ty with
  | some (_, [t]) =>
    if isSliceIteratorState ty && isRetagTy ty then asSliceRef t else none
  | _ => none

theorem asCursor_inv {ty : MirTy} {mu : Mutability} {w : IntWidth} {s : Bool}
    (h : asCursor ty = some (mu, w, s)) :
    ∃ l, ty = .struct_ l [.ref mu (.slice (.int w s))] ∧
      isSliceIteratorState ty = true ∧ isRetagTy ty = true := by
  unfold asCursor at h
  cases h1 : asStruct ty with
  | none => rw [h1] at h; injection h
  | some q =>
    exact match q, h1 with
    | (_, []), h1 => by rw [h1] at h; injection h
    | (_, _ :: _ :: _), h1 => by rw [h1] at h; injection h
    | (l, [t]), h1 => by
      rw [h1] at h
      dsimp only at h
      cases h2 : isSliceIteratorState ty && isRetagTy ty with
      | false => rw [h2] at h; injection h
      | true =>
        rw [h2] at h
        have h3 := asSliceRef_eq (show asSliceRef t = _ from h)
        subst h3
        exact ⟨l, asStruct_eq h1, bool_and_left h2, bool_and_right h2⟩

/-- What remains of a description if the value is wrapped or split. -/
@[expose] def AV.lastPart : AV → AV
  | .apart => .apart
  | _ => .any

/-- Transfer of `iter` and `iter_mut` on a slice. -/
@[expose] noncomputable def absSliceIter (st : List AS)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, a1)] =>
    match asCursor dstTy with
    | some (mu, w, s) =>
      if a1.isFree && MirTy.beq t1 (.ref mu (.slice (.int w s))) then
        some ⟨a1.lastPart, st, false⟩
      else none
    | none => none
  | _ => none

/-- Transfer of `IntoIterator::into_iter` on an iterator over a slice. -/
@[expose] noncomputable def absSliceIntoIter (st : List AS)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, a1)] =>
    if a1.isFree && (asCursor t1).isSome && MirTy.beq t1 dstTy then
      some ⟨a1.lastPart, st, false⟩
    else none
  | _ => none

/-- Transfer of `Iterator::next` on an iterator that a local holds. -/
@[expose] noncomputable def absSliceNext (st : List AS)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, .own k)] =>
    match asRef t1, Trusted.MirSemantics.getElem? st k with
    | some (.mut, pt), some (.cell _) =>
      match asCursor pt with
      | some (mu, w, s) =>
        if MirTy.beq dstTy (.option (.ref mu (.int w s))) then
          some ⟨.any, setSlot k (.cell .any) st, false⟩
        else none
      | none => none
    | _, _ => none
  | _ => none

theorem AVOk.lastPart {W : WriteSet} {B : MemoryState} {tys : List MirTy}
    {ls : List LocalSlot} {a : AV} {ty : MirTy} {v : Val}
    (hf : a.isFree = true) (h : AVOk W B tys ls ty a v) :
    AVOk W B tys ls ty a.lastPart v := by
  cases a with
  | apart => exact h
  | _ => exact h.free hf

/-! ## Splitting off the first element -/

/-- `q`, moved by `d` bytes. -/
@[expose] def movedBy (q : PtrVal) (d : Nat) : PtrVal where
  allocId := q.allocId
  offsetBytes := UInt64.ofNat (q.offsetBytes.toNat + d)
  width := q.width

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- The first element of a slice, and the rest. -/
theorem SliceTo.next {mu : Bool} {w : IntWidth} {q : PtrVal} {len : UInt64}
    {n : Nat} (hS : SliceTo B W mu w q len) (hn : len.toNat = n + 1)
    (hWf : MemWf m) (hExt : MemExt W B m) (s : Bool) :
    ∃ aid a, q.allocId = some aid ∧ look m aid = some a ∧ a.live = true ∧
      q.offsetBytes.toNat + (intLayout w).size ≤ a.bytes.length ∧
      1 * (intLayout w).size < isizeMaxBytes ∧
      PointsTo B W mu (.int w s) aid q.offsetBytes.toNat ∧
      SliceTo B W mu w (movedBy q (1 * (intLayout w).size))
        (UInt64.ofNat n) ∧
      (OffLimits W w q len → OffLimits W w
        (movedBy q (1 * (intLayout w).size)) (UInt64.ofNat n)) := by
  exact match hS with
  | ⟨_, _, .inl ⟨_, h0, _⟩⟩ => by rw [hn] at h0; injection h0
  | ⟨hw, hSz, .inr ⟨aid, a, hq, ha, hLive, hMut, hAl, hIn, hInit, hWr⟩⟩ => by
    rw [hn, Nat.succ_mul] at hSz hIn
    rw [hn] at hMut
    have hTot : ∀ {i : Nat}, i < n * (intLayout w).size + (intLayout w).size →
        i < len.toNat * (intLayout w).size := by
      intro i hi
      rw [hn, Nat.succ_mul]
      exact hi
    have hOne : (intLayout w).size ≤
        n * (intLayout w).size + (intLayout w).size := Nat.le_add_left _ _
    have hFirst : q.offsetBytes.toNat + (intLayout w).size ≤ a.bytes.length :=
      Nat.le_trans (Nat.add_le_add_left hOne _) hIn
    exact match hExt.keep aid a ha with
    | ⟨a', ha', hEv⟩ => by
      have hSmall : a.bytes.length < isizeMaxBytes := by
        rw [← hEv.len]
        exact (hWf aid a' ha').2
      have hTo : (movedBy q (1 * (intLayout w).size)).offsetBytes.toNat =
          q.offsetBytes.toNat + (intLayout w).size := by
        change (UInt64.ofNat (q.offsetBytes.toNat +
          1 * (intLayout w).size)).toNat = _
        rw [Nat.one_mul]
        exact toNat_uint64_ofNat_lt (Nat.lt_trans
          (Nat.lt_of_le_of_lt hFirst hSmall) (by decide))
      have hN : (UInt64.ofNat n).toNat = n := by
        refine toNat_uint64_ofNat_lt ?_
        have h64 := len.toBitVec.isLt
        have h65 : n + 1 < Nat.pow 2 64 := by rw [← hn]; exact h64
        exact Nat.lt_trans (Nat.lt_succ_self n) h65
      have hStep : ∀ {i : Nat}, i < n * (intLayout w).size →
          (intLayout w).size + i < len.toNat * (intLayout w).size := by
        intro i hi
        refine hTot ?_
        rw [Nat.add_comm]
        exact Nat.add_lt_add_right hi _
      refine ⟨aid, a', hq, ha', hEv.live.trans hLive,
        by rw [hEv.len]; exact hFirst, ?_, ?_, ?_, fun hO b i hb hi => ?_⟩
      · rw [Nat.one_mul]
        exact Nat.lt_of_le_of_lt hOne hSz
      · refine ⟨a, intLayout w, _, [aid], pointeeLeaves_int w s, ha, hLive,
          fun h => hMut h (Nat.zero_lt_succ n), hAl, hFirst, ?_, rfl, ?_⟩
        · intro p hp
          cases hp with
          | tail _ h => cases h
          | head =>
            refine ⟨?_, fun j hj => ?_⟩
            · rw [Nat.zero_add, length_drop]
              exact le_sub_of_add_le hFirst
            · refine (hInit j (hTot (Nat.lt_of_lt_of_le hj hOne))).congr ?_
              rw [getElem?_drop, Nat.zero_add]
        · intro p hp
          cases hp with
          | tail _ h => cases h
          | head =>
            intro hmu j hj
            rw [Nat.add_zero]
            exact hWr hmu j (hTot (Nat.lt_of_lt_of_le hj hOne))
      · refine ⟨hw, ?_, .inr ⟨aid, a, hq, ha, hLive, fun h _ =>
          hMut h (Nat.zero_lt_succ n), ?_, ?_, fun i hi => ?_,
          fun h i hi => ?_⟩⟩
        · rw [hN]
          exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hSz
        · rw [hTo]
          have hD := intSize_dvd w 1
          rw [Nat.one_mul] at hD
          exact isAligned_add hAl (Nat.le_refl _) hD
        · rw [hTo, hN, Nat.add_assoc, Nat.add_comm (intLayout w).size]
          exact hIn
        · rw [hN] at hi
          rw [hTo, Nat.add_assoc]
          exact hInit _ (hStep hi)
        · rw [hN] at hi
          rw [hTo, Nat.add_assoc]
          exact hWr h _ (hStep hi)
      · rw [hN] at hi
        rw [hTo, Nat.add_assoc]
        exact hO b _ hb (hStep hi)

/-- One step of the iterator state. -/
theorem sliceTake_ok {mu : Bool} {w : IntWidth} {q : PtrVal} {len : UInt64}
    (hS : SliceTo B W mu w q len) (hWf : MemWf m) (hExt : MemExt W B m)
    (s : Bool) :
    sliceIteratorTake m (.int w s) (.slicePtr q len) 1 false = .ok none ∨
      ∃ aid tail rest, sliceIteratorTake m (.int w s) (.slicePtr q len) 1
          false = .ok (some (.ptr q, .slicePtr tail rest)) ∧
        q.allocId = some aid ∧
        PointsTo B W mu (.int w s) aid q.offsetBytes.toNat ∧
        SliceTo B W mu w tail rest ∧
        (OffLimits W w q len → OffLimits W w tail rest) := by
  cases hn : len.toNat with
  | zero =>
    refine .inl ?_
    unfold sliceIteratorTake sliceIteratorStep
    dsimp only
    rw [layout_int]
    dsimp only
    rw [hn]
    rfl
  | succ n =>
    refine .inr ?_
    exact match hS.next hn hWf hExt s with
    | ⟨aid, a, hq, ha, hLive, hIn, hSz, hP, hT, hO⟩ => by
      refine ⟨aid, _, _, ?_, hq, hP, hT, hO⟩
      unfold sliceIteratorTake sliceIteratorStep
      dsimp only
      rw [layout_int]
      dsimp only
      rw [hn]
      change (match ptrAddInMem m (intLayout w).size q 1 with
        | .error k => Except.error k
        | .ok tail => Except.ok (some (Val.ptr q, Val.slicePtr tail
          (UInt64.ofNat n)))) = _
      have hAdd : ptrAddInMem m (intLayout w).size q 1 =
          .ok (movedBy q (1 * (intLayout w).size)) := by
        have hf : findAllocation aid m.allocations = some a := ha
        have hIn' : q.offsetBytes.toNat + 1 * (intLayout w).size ≤
            a.bytes.length := by
          rw [Nat.one_mul]
          exact hIn
        unfold ptrAddInMem movedBy
        dsimp only
        rw [nat_blt_true hSz, hq]
        dsimp only
        rw [hf]
        dsimp only
        rw [hLive, nat_ble_true hIn']
        rfl
      rw [hAdd]

/-- The memory that the iterator state reaches: that of its slice. -/
theorem cursor_spans (l : StructLayout) (mu : Mutability) (w : IntWidth)
    (s : Bool) (q : PtrVal) (len : UInt64) :
    refAccessSpans (.struct_ l [.ref mu (.slice (.int w s))])
        (.tuple [.slicePtr q len]) =
      match q.allocId with
      | some aid => [(Mutability.beq mu .mut, aid, q.offsetBytes.toNat,
          len.toNat * (intLayout w).size)]
      | none => [] := by
  change (match layoutOfTyV2 (.int w s), q.allocId with
    | some lay, some aid => [(Mutability.beq mu .mut, aid,
        q.offsetBytes.toNat, len.toNat * lay.size)]
    | _, _ => []) ++ [] = _
  rw [layout_int]
  cases q.allocId <;> rfl

/-- The state of an iterator passes the check for values that enter a call. -/
theorem cursor_valid {l : StructLayout} {mu : Mutability} {w : IntWidth}
    {s : Bool} {v : Val}
    (hv : ValOk m W (.struct_ l [.ref mu (.slice (.int w s))]) v)
    (hR : isRetagTy (.struct_ l [.ref mu (.slice (.int w s))]) = true) :
    tryPayloadValidV2 m (.struct_ l [.ref mu (.slice (.int w s))]) v =
      true := by
  unfold tryPayloadValidV2
  rw [hv.refsValid hR]
  exact match hv.struct_inv with
  | ⟨[], _, h⟩ => h.elim
  | ⟨_ :: _ :: _, _, h⟩ => h.2.elim
  | ⟨[x], he, h⟩ => by
    subst he
    exact match h.1.slice_ptr with
    | ⟨q, len, hx, _⟩ => by
      subst hx
      change spansPairwiseDisjoint (refAccessSpans
        (.struct_ l [.ref mu (.slice (.int w s))])
        (.tuple [.slicePtr q len])) = true
      rw [cursor_spans]
      cases q.allocId <;> rfl

/-- An iterator that lends nothing is not stored again at its end. -/
theorem next_none {m : MemoryState} {ty : MirTy} {p : PtrVal}
    {step : Val → Except FaultKind (Val × Val)}
    {store : MemPlace → Val → Except FaultKind MemoryState} {lay : LayoutData}
    {place : MemPlace} {v u : Val}
    (hV : refValidInMem m .mut ty (.ptr p) = .ok ())
    (hLay : layoutOfTyV2 ty = some lay)
    (hEnd : loadMutSwapEndpointV2 m ty lay p = .ok (some place, v))
    (hStep : step v = .ok (.optionVal none, u))
    (hB : isBufferCursorV2 ty = false) :
    execIteratorNext m ty p step store = .ok (.optionVal none, m) := by
  unfold execIteratorNext
  rw [hV, hLay]
  dsimp only
  rw [hEnd]
  dsimp only
  rw [hStep]
  dsimp only
  rw [hB]
  cases ty with
  | struct_ l fs =>
    exact match fs with
    | [] | [_] => rfl
    | _ :: b :: _ :: _ => by
      cases b with
      | int w s => cases w <;> cases s <;> rfl
      | _ => rfl
    | [_, b] => by
      cases b with
      | int w s =>
        cases w <;> cases s <;> first
          | rfl
          | (cases v with
            | tuple vs =>
              exact match vs with
              | [] | [_] => rfl
              | _ :: x :: _ :: _ | [_, x] => by cases x <;> rfl
            | _ => rfl)
      | _ => rfl
  | _ => rfl

/-- The spans of the two arguments of `next` are those of their references. -/
theorem nextSpans_plain {l : StructLayout} {fs : List MirTy}
    (hS : isSliceIteratorState (.struct_ l fs) = true)
    (hL : lendsMore (.struct_ l fs) = false)
    (hH : tyListHasHeapHandleV2 fs = false)
    (hN : tyListHasNestedHeapHandleV2 fs = false) (m : MemoryState)
    (vs : List Val) :
    valueAccessSpansList m [.ref .mut (.struct_ l fs), .struct_ l fs] vs =
      refAccessSpansList [.ref .mut (.struct_ l fs), .struct_ l fs] vs := by
  have hHolder : isRefHolderTyV2 (.struct_ l fs) = false := by
    change (tyListHasPtrOrRefLeafV2 fs && !isSliceIteratorState _ && _) = false
    rw [hS]
    cases tyListHasPtrOrRefLeafV2 fs <;> rfl
  have hNest : tyListHasNestedHeapHandleV2
      [.ref .mut (.struct_ l fs), .struct_ l fs] = false := by
    rw [tyListHasNestedHeapHandleV2, tyHasNestedHeapHandleV2, hHolder]
    change ((isBytePairV2 (.struct_ l fs) || tyListHasHeapHandleV2 fs) ||
      (tyListHasNestedHeapHandleV2 fs || false)) = false
    rw [(lendsNothing hL).pair, hH, hN]
    rfl
    exact fun _ eq => nomatch eq
  rw [valueSpans_plain (by
    change (isByteViewRefV2 _ || (false || false)) = false
    rw [(lendsNothing hL).viewRef]
    rfl)]
  unfold plainSpansList
  rw [hNest]
  rfl

/-- What `next` computes from a valid state in the memory of a local. -/
theorem sliceNext_value {l : StructLayout} {mu : Mutability} {w : IntWidth}
    {s : Bool} {aid : AllocId} {lay : LayoutData} {q : PtrVal} {len : UInt64}
    (hLay : layoutOfTyV2 (.struct_ l [.ref mu (.slice (.int w s))]) = some lay)
    (hS : isSliceIteratorState (.struct_ l [.ref mu (.slice (.int w s))]) =
      true)
    (hR : isRetagTy (.struct_ l [.ref mu (.slice (.int w s))]) = true)
    (hL : lendsMore (.struct_ l [.ref mu (.slice (.int w s))]) = false)
    (hv : ValOk m W (.struct_ l [.ref mu (.slice (.int w s))])
      (.tuple [.slicePtr q len]))
    (hNe : ∀ aid', q.allocId = some aid' → aid ≠ aid') :
    sliceNextValue m (.struct_ l [.ref mu (.slice (.int w s))])
        ⟨some aid, 0, .isize⟩ (.tuple [.slicePtr q len]) =
      match sliceIteratorTake m (.int w s) (.slicePtr q len) 1 false with
      | .error k => .error k
      | .ok none => .ok (.optionVal none, .tuple [.slicePtr q len])
      | .ok (some (x, tail)) => .ok (.optionVal (some x), .tuple [tail]) := by
  have hSpans : spansPairwiseDisjoint (valueAccessSpansList m
      [.ref .mut (.struct_ l [.ref mu (.slice (.int w s))]),
        .struct_ l [.ref mu (.slice (.int w s))]]
      [.ptr ⟨some aid, 0, .isize⟩, .tuple [.slicePtr q len]]) = true := by
    rw [nextSpans_plain hS hL rfl rfl]
    change spansPairwiseDisjoint
      ((match layoutOfTyV2 (.struct_ l [.ref mu (.slice (.int w s))]),
          some aid with
        | some lay, some aid => [(true, aid, (0 : UInt64).toNat, lay.size)]
        | _, _ => []) ++ (refAccessSpans
          (.struct_ l [.ref mu (.slice (.int w s))])
          (.tuple [.slicePtr q len]) ++ [])) = true
    rw [hLay, cursor_spans]
    cases hq : q.allocId with
    | none => rfl
    | some aid' =>
      change (spanDisjoint (true, aid, (0 : UInt64).toNat, lay.size)
        (Mutability.beq mu .mut, aid', q.offsetBytes.toNat,
          len.toNat * (intLayout w).size) && true && (true && true)) = true
      rw [disjoint_of_ne (hNe aid' hq)]
      rfl
  unfold sliceNextValue
  rw [hv.refsValid hR, hSpans, (lendsNothing hL).cursor]
  rfl

/-- One call of `next` on the state in the memory of a local, if `hStep` says
what `next` computes. -/
theorem next_exec (h : FrameOk W B tys st ls m) {k : LocalId} {a a' : AV}
    {aid : AllocId} {ty item : MirTy}
    (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hst : Trusted.MirSemantics.getElem? st k = some (.cell a))
    (hB : isBorrowable ty = true) (hs : a'.isSimple = true)
    (hl : Trusted.MirSemantics.getElem? ls k = some (.indirect ⟨aid, 0⟩))
    (hStep : ∀ v lay, layoutOfTyV2 ty = some lay → look B aid = none →
      AVOk W B tys ls ty a v →
      (sliceNextValue m ty ⟨some aid, 0, .isize⟩ v =
          .ok (.optionVal none, v) ∧ AVOk W B tys ls ty a' v) ∨
        ∃ x u, sliceNextValue m ty ⟨some aid, 0, .isize⟩ v =
            .ok (.optionVal (some x), u) ∧ ValOk B W item x ∧
          AVOk W B tys ls ty a' u) :
    ∃ v m', execIteratorNext m ty ⟨some aid, 0, .isize⟩
        (sliceNextValue m ty ⟨some aid, 0, .isize⟩) (storeIndirectV2 m ty) =
          .ok (v, m') ∧
      FrameOk W B tys (setSlot k (.cell a') st) ls m' ∧
      ValOk B W (.option item) v := by
  have hV := own_refValid h .mut hty hst hB hl
  exact match h.slot hty hst with
  | ⟨sl, hl', hOk⟩ => by
    rw [hl] at hl'
    injection hl' with hl'
    subst hl'
    exact match hOk with
    | ⟨_, aid', al, lay, v, hsl, hal, hLive, hMut, hLay, hAl, hLen, hDec,
        hAV⟩ => by
      injection hsl with hsl
      injection hsl with hsl _
      subst hsl
      have hf : findAllocation aid m.allocations = some al := hal
      have hLoad := load_whole hal hLive hLay hAl hLen hDec
      have hEnd : loadMutSwapEndpointV2 m ty lay ⟨some aid, 0, .isize⟩ =
          .ok (some ⟨aid, 0⟩, v) := by
        unfold loadMutSwapEndpointV2
        dsimp only
        rw [hf]
        dsimp only
        rw [hLive, hMut]
        have hG : (!true || (Nat.blt 0 lay.size &&
            !Mutability.beq .mut .mut)) = false := by
          cases Nat.blt 0 lay.size <;> rfl
        rw [hG]
        change (match loadIndirectV2 m ty ⟨aid, 0⟩ with
          | .error k => Except.error k
          | .ok none => Except.error FaultKind.undefined
          | .ok (some v) => Except.ok (some (⟨aid, 0⟩ : MemPlace), v)) = _
        rw [hLoad]
      induction hStep v lay hLay (h.fresh k aid 0 hl) hAV with
      | inl hN =>
        refine ⟨.optionVal none, m, next_none hV hLay hEnd hN.1
          (lendsNothing (isBorrowable_plain hB)).cursor, ?_, .ofNone⟩
        · have hNo : ∀ j o, j ≠ k → Trusted.MirSemantics.getElem? ls j ≠
              some (.indirect ⟨aid, o⟩) := fun j o hne hc =>
            hne (h.apart j k aid o 0 hc hl)
          exact h.step hty (setElem?_self hl) (.inl rfl)
            (fun aid' o he => by
              injection he with he
              injection he with he _
              subst he
              exact ⟨h.fresh k aid 0 hl, hNo⟩)
            ⟨hs, aid, al, lay, _, rfl, hal, hLive, hMut, hLay, hAl, hLen,
              hDec, hN.2⟩
      | inr hS =>
        exact match hS with
        | ⟨x, u, hE, hX, hU⟩ => by
          exact match h.store_cell (a := a') hty hst hB hs hU with
          | ⟨aid2, m', hl2, hStore, hF2⟩ => by
            rw [hl] at hl2
            injection hl2 with hl2
            injection hl2 with hl2
            injection hl2 with hl2 _
            subst hl2
            refine ⟨.optionVal (some x), m', ?_, hF2, .ofSome hX⟩
            unfold execIteratorNext
            rw [hV, hLay]
            dsimp only
            rw [hEnd]
            dsimp only
            rw [hE]
            dsimp only
            rw [hStore]

/-- A call of `next` on such an iterator. -/
theorem sliceNext_dispatch (body : Body) (m : MemoryState) {ty item : MirTy}
    {p : PtrVal} (hB : isBufferCursorV2 ty = false)
    (hI : sliceIteratorItem ty = some item)
    (hS : isSliceIteratorState ty = true) :
    coreExec body m .sliceNext [(.ref .mut ty, .ptr p)] (.option item) =
      CoreCallOutcome.ofExcept (execIteratorNext m ty p
        (sliceNextValue m ty p) (storeIndirectV2 m ty)) := by
  have hC : cursorItemWith isBufferCursorV2 ty = some item := by
    unfold cursorItemWith
    rw [hB]
    exact hI
  change (match cursorItemWith isBufferCursorV2 ty with
    | none => _
    | some item' =>
      if !(isSliceIteratorState ty || _ || _) ||
          !MirTy.beq (.option item) (.option item') then
        CoreCallOutcome.fault .unsupported
      else _) = _
  rw [hC]
  dsimp only
  rw [hS, mirTy_beq_refl]
  rfl

/-- A slice does not lie in memory that is not part of the snapshot. -/
theorem SliceTo.ne_fresh {mu : Bool} {w : IntWidth} {q : PtrVal}
    {len : UInt64} {aid : AllocId} (hS : SliceTo B W mu w q len)
    (hNew : look B aid = none) : ∀ b, q.allocId = some b → aid ≠ b := by
  intro b hq hc
  subst hc
  exact match hS with
  | ⟨_, _, .inl ⟨h0, _⟩⟩ => by rw [h0] at hq; injection hq
  | ⟨_, _, .inr ⟨b, a', h0, h1, _⟩⟩ => by
    rw [h0] at hq
    injection hq with hq
    subst hq
    rw [hNew] at h1
    injection h1

/-- One call of `next` on an iterator over one slice. -/
theorem sliceNext_exec (h : FrameOk W B tys st ls m) {k : LocalId} {a : AV}
    {aid : AllocId} {l : StructLayout} {mu : Mutability} {w : IntWidth}
    {s : Bool} (hty : Trusted.MirSemantics.getElem? tys k =
      some (.struct_ l [.ref mu (.slice (.int w s))]))
    (hst : Trusted.MirSemantics.getElem? st k = some (.cell a))
    (hB : isBorrowable (.struct_ l [.ref mu (.slice (.int w s))]) = true)
    (hS : isSliceIteratorState (.struct_ l [.ref mu (.slice (.int w s))]) =
      true)
    (hR : isRetagTy (.struct_ l [.ref mu (.slice (.int w s))]) = true)
    (hl : Trusted.MirSemantics.getElem? ls k = some (.indirect ⟨aid, 0⟩)) :
    ∃ v m', execIteratorNext m (.struct_ l [.ref mu (.slice (.int w s))])
        ⟨some aid, 0, .isize⟩ (sliceNextValue m
          (.struct_ l [.ref mu (.slice (.int w s))]) ⟨some aid, 0, .isize⟩)
        (storeIndirectV2 m (.struct_ l [.ref mu (.slice (.int w s))])) =
          .ok (v, m') ∧
      FrameOk W B tys (setSlot k (.cell .any) st) ls m' ∧
      ValOk B W (.option (.ref mu (.int w s))) v := by
  have hFree : a.isFree = true := by
    exact match h.slot hty hst with
    | ⟨_, _, hs, _⟩ => by cases a <;> first | rfl | injection hs
  refine next_exec h hty hst hB rfl hl (fun v lay hLay hNew hAV => ?_)
  have hOk := hAV.free hFree
  exact match hOk.struct_inv with
  | ⟨[], _, hF⟩ => hF.elim
  | ⟨_ :: _ :: _, _, hF⟩ => hF.2.elim
  | ⟨[x], he, hF⟩ => by
    subst he
    exact match hF.1.slice_ptr with
    | ⟨q, len, hx, hSl⟩ => by
      subst hx
      have hStep := sliceNext_value hLay hS hR (isBorrowable_plain hB)
        (ValOk.ext h.ext hOk) (hSl.ne_fresh hNew)
      induction sliceTake_ok hSl h.wf h.ext s with
      | inl hT =>
        rw [hT] at hStep
        exact .inl ⟨hStep, hOk⟩
      | inr hT =>
        exact match hT with
        | ⟨b, tail, rest, hT, hq, hP, hRest, _⟩ => by
          rw [hT] at hStep
          exact .inr ⟨_, _, hStep, .ref ⟨hSl.1, b, hq, hP⟩,
            .struct_ ⟨.slice hRest, True.intro⟩⟩

/-! ## Transfer -/

/-- `absSliceIter` is sound. -/
theorem absSliceIter_ok (h : FrameOk W B tys st ls m) {body : Body}
    {args : List (MirTy × AV)} {vs : List (MirTy × Val)} {dstTy : MirTy}
    {r : CoreRes} (ha : absSliceIter st args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body .sliceIter vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | _ :: _ :: _, ha, _ => by injection ha
  | [(t1, a1)], ha, hArgs => by
    exact match hArgs.one with
    | ⟨v1, hvs, h1⟩ => by
      subst hvs
      unfold absSliceIter at ha
      dsimp only at ha
      cases hc : asCursor dstTy with
      | none => rw [hc] at ha; injection ha
      | some q =>
        exact match q, hc with
        | (mu, w, s), hc => by
          rw [hc] at ha
          dsimp only at ha
          cases hg : a1.isFree &&
              MirTy.beq t1 (.ref mu (.slice (.int w s))) with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            injection ha with ha
            subst ha
            have hT := mirTy_beq_sound _ _ (bool_and_right hg)
            subst hT
            exact match asCursor_inv hc with
            | ⟨l, hD, hS, hR⟩ => by
              subst hD
              have hNew : ValOk B W (.struct_ l [.ref mu (.slice (.int w s))])
                  (.tuple [v1]) :=
                .struct_ ⟨h1.free (bool_and_left hg), True.intro⟩
              have hm := ValOk.ext h.ext hNew
              have hA : AVOk W B tys ls
                  (.struct_ l [.ref mu (.slice (.int w s))]) a1.lastPart
                    (.tuple [v1]) := by
                cases a1 with
                | apart =>
                  refine ⟨hNew, ?_⟩
                  exact match h1.1.slice_ptr with
                  | ⟨p, len, hv, _⟩ => by
                    subst hv
                    have hO := h1.2
                    cases hO with
                    | slice hO => exact .iter hO
                | _ => exact hNew
              refine .inr ⟨.tuple [v1], m, ?_, h, hA⟩
              have hE : coreExec body m .sliceIter
                  [(.ref mu (.slice (.int w s)), v1)]
                  (.struct_ l [.ref mu (.slice (.int w s))]) =
                  makeSliceIterator m (.struct_ l [.ref mu (.slice (.int w s))])
                    [.ref mu (.slice (.int w s))] [v1] := by
                cases mu <;> rfl
              rw [hE]
              change (if !(isSliceIteratorState
                    (.struct_ l [.ref mu (.slice (.int w s))]) || _ || _) ||
                  !MirTy.beq (.struct_ l [.ref mu (.slice (.int w s))])
                    (.struct_ l [.ref mu (.slice (.int w s))]) then
                  CoreCallOutcome.fault .unsupported
                else if !checkValV2 (.tuple [v1])
                    (.struct_ l [.ref mu (.slice (.int w s))]) ||
                  !tryPayloadValidV2 m
                    (.struct_ l [.ref mu (.slice (.int w s))]) (.tuple [v1])
                then _ else .ok (.tuple [v1]) m) = _
              rw [hS, mirTy_beq_refl, hNew.check, cursor_valid hm hR]
              rfl

/-- `absSliceIntoIter` is sound. -/
theorem absSliceIntoIter_ok (h : FrameOk W B tys st ls m) {body : Body}
    {args : List (MirTy × AV)} {vs : List (MirTy × Val)} {dstTy : MirTy}
    {r : CoreRes} (ha : absSliceIntoIter st args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body .sliceIntoIter vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | _ :: _ :: _, ha, _ => by injection ha
  | [(t1, a1)], ha, hArgs => by
    exact match hArgs.one with
    | ⟨v1, hvs, h1⟩ => by
      subst hvs
      unfold absSliceIntoIter at ha
      dsimp only at ha
      cases hg : a1.isFree && (asCursor t1).isSome && MirTy.beq t1 dstTy with
      | false => rw [hg] at ha; injection ha
      | true =>
        rw [hg] at ha
        injection ha with ha
        subst ha
        have g1 := bool_and_left hg
        have hT := mirTy_beq_sound _ _ (bool_and_right hg)
        subst hT
        have hC := bool_and_right g1
        cases hc : asCursor t1 with
        | none => rw [hc] at hC; injection hC
        | some q =>
          exact match q, hc with
          | (mu, w, s), hc => by
            exact match asCursor_inv hc with
            | ⟨l, hD, hS, hR⟩ => by
              subst hD
              have hv := h1.free (bool_and_left g1)
              refine .inr ⟨v1, m, ?_, h, h1.lastPart (bool_and_left g1)⟩
              change (if !(isSliceIteratorState
                    (.struct_ l [.ref mu (.slice (.int w s))]) || _ || _ || _)
                  || !MirTy.beq (.struct_ l [.ref mu (.slice (.int w s))])
                    (.struct_ l [.ref mu (.slice (.int w s))]) then
                  CoreCallOutcome.fault .unsupported
                else if !tryPayloadValidV2 m
                    (.struct_ l [.ref mu (.slice (.int w s))]) v1 then _
                else .ok v1 m) = _
              rw [hS, mirTy_beq_refl, cursor_valid (ValOk.ext h.ext hv) hR]
              rfl

/-- `absSliceNext` is sound. -/
theorem absSliceNext_ok (h : FrameOk W B tys st ls m) {body : Body}
    {args : List (MirTy × AV)} {vs : List (MirTy × Val)} {dstTy : MirTy}
    {r : CoreRes} (ha : absSliceNext st args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body .sliceNext vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | (_, a1) :: _ :: _, ha, _ => by cases a1 <;> injection ha
  | [(t1, a1)], ha, hArgs => by
    cases a1 with
    | own k =>
      exact match hArgs.one with
      | ⟨v1, hvs, h1⟩ => by
        subst hvs
        unfold absSliceNext at ha
        dsimp only at ha
        cases hr : asRef t1 with
        | none => rw [hr] at ha; injection ha
        | some q =>
          cases hst : Trusted.MirSemantics.getElem? st k with
          | none =>
            rw [hr, hst] at ha
            exact match q, ha with
            | (.shared, _), ha => by injection ha
            | (.mut, _), ha => by injection ha
          | some sl =>
            rw [hr, hst] at ha
            exact match q, hr, ha with
            | (.shared, pt), hr, ha => by cases sl <;> injection ha
            | (.mut, pt), hr, ha => by
              cases sl with
              | cell a =>
                dsimp only at ha
                cases hc : asCursor pt with
                | none => rw [hc] at ha; injection ha
                | some q =>
                  exact match q, hc with
                  | (mu, w, s), hc => by
                    rw [hc] at ha
                    dsimp only at ha
                    cases hg : MirTy.beq dstTy
                        (.option (.ref mu (.int w s))) with
                    | false => rw [hg] at ha; injection ha
                    | true =>
                      rw [hg] at ha
                      injection ha with ha
                      subst ha
                      have e1 := asRef_eq hr
                      have e2 := mirTy_beq_sound _ _ hg
                      subst e1
                      subst e2
                      exact match asCursor_inv hc with
                      | ⟨l, hD, hS, hR⟩ => by
                        subst hD
                        exact match h1 with
                        | ⟨mu', pt, aid, ht, hB, hty, hl, hv⟩ => by
                          injection ht with _ ht
                          subst ht
                          subst hv
                          exact match sliceNext_exec h hty hst hB hS hR hl with
                          | ⟨v, m', hE, hF, hOk⟩ => by
                            refine .inr ⟨v, m', ?_, hF, hOk⟩
                            rw [sliceNext_dispatch body m
                              (lendsNothing (isBorrowable_plain hB)).cursor rfl
                              hS, hE]
                            rfl
              | _ => injection ha
    | _ => injection ha

end

end Anneal.AutoV2
