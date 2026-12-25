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
public import Anneal.AutoV2.Apart
public import Anneal.AutoV2.CoreRange
public import Anneal.AutoV2.CoreSlice
public import Anneal.AutoV2.CoreVec
public import Anneal.AutoV2.MutSpans
public import Anneal.AutoV2.Stmt

public section

/-!
# Iterating over two slices of integers (`Anneal.AutoV2.CoreZip`)

The second slice of a zip is shared. If the first one is mutable, the frame may
write none of the second (`Apart`), so the two are disjoint.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The value ends in a shared slice that the frame may not write. -/
@[expose] def AV.isApart : AV → Bool
  | .apart => true
  | _ => false

/-- A slice of mutability `mu` can be zipped with one that `a` describes. -/
@[expose] noncomputable def zipOk (mu : Mutability) (a : AV) : Bool :=
  Mutability.beq mu .shared || a.isApart

/-- The state of an iterator over two slices, of which the second is shared. -/
@[expose] noncomputable def asZip (ty : MirTy) :
    Option (Mutability × (IntWidth × Bool) × IntWidth × Bool) :=
  match asStruct ty with
  | some (_, [t, u]) =>
    if isSliceIteratorState ty && isRetagTy ty then
      match asSliceRef t, asSliceRef u with
      | some (mu, w, s), some (.shared, w', s') => some (mu, (w, s), w', s')
      | _, _ => none
    else none
  | _ => none

/-- The argument of `zip`: a shared slice, or an iterator over one. -/
@[expose] noncomputable def asSecond (ty : MirTy) : Option (IntWidth × Bool) :=
  match asSliceRef ty, asCursor ty with
  | some (.shared, w, s), _ => some (w, s)
  | none, some (.shared, w, s) => some (w, s)
  | _, _ => none

/-- Transfer of `Iterator::zip`. -/
@[expose] noncomputable def absSliceZip (st : List AS)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, a1), (t2, a2)] =>
    match asCursor t1, asSecond t2, asStruct dstTy with
    | some (mu, w, s), some (w', s'), some (_, fs) =>
      if a1.isFree && a2.isFree && zipOk mu a2 &&
          MirTy.beqList fs [.ref mu (.slice (.int w s)),
            .ref .shared (.slice (.int w' s'))] &&
          (isSliceIteratorState dstTy && isRetagTy dstTy) then
        some ⟨a2.lastPart, st, false⟩
      else none
    | _, _, _ => none
  | _ => none

/-- Transfer of `IntoIterator::into_iter` on a zipped iterator. -/
@[expose] noncomputable def absZipIntoIter (st : List AS)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, a1)] =>
    match asZip t1 with
    | some (mu, _) =>
      if a1.isFree && zipOk mu a1 && MirTy.beq t1 dstTy then
        some ⟨a1.lastPart, st, false⟩
      else none
    | none => none
  | _ => none

/-- Transfer of `Iterator::next` on a zipped iterator that a local holds. -/
@[expose] noncomputable def absZipNext (st : List AS)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, .own k)] =>
    match asRef t1, Trusted.MirSemantics.getElem? st k with
    | some (.mut, pt), some (.cell a) =>
      match asZip pt with
      | some (mu, (w, s), w', s') =>
        if zipOk mu a && MirTy.beq dstTy (.option (.tuple
            [.ref mu (.int w s), .ref .shared (.int w' s')])) then
          some ⟨.any, setSlot k (.cell a.lastPart) st, false⟩
        else none
      | none => none
    | _, _ => none
  | _ => none

theorem asZip_inv {ty : MirTy} {mu : Mutability} {q : IntWidth × Bool}
    {w' : IntWidth} {s' : Bool} (h : asZip ty = some (mu, q, w', s')) :
    ∃ l, ty = .struct_ l [.ref mu (.slice (.int q.1 q.2)),
        .ref .shared (.slice (.int w' s'))] ∧
      isSliceIteratorState ty = true ∧ isRetagTy ty = true := by
  unfold asZip at h
  induction h1 : asStruct ty with
  | none => rw [h1] at h; injection h
  | some r =>
    exact match r, h1 with
    | (_, []), h1 => by rw [h1] at h; injection h
    | (_, [_]), h1 => by rw [h1] at h; injection h
    | (_, _ :: _ :: _ :: _), h1 => by rw [h1] at h; injection h
    | (l, [t, u]), h1 => by
      rw [h1] at h
      dsimp only at h
      induction h2 : isSliceIteratorState ty && isRetagTy ty with
      | false => rw [h2] at h; injection h
      | true =>
        rw [h2] at h
        induction h3 : asSliceRef t with
        | none => rw [h3] at h; injection h
        | some x =>
          induction h4 : asSliceRef u with
          | none =>
            rw [h3, h4] at h
            exact match x, h with
            | (_, _, _), h => by injection h
          | some y =>
            rw [h3, h4] at h
            exact match x, y, h3, h4, h with
            | (_, _, _), (.mut, _, _), _, _, h => by injection h
            | (mu1, w1, s1), (.shared, w2, s2), h3, h4, h => by
              injection h with h
              injection h with e1 h
              injection h with e2 h
              injection h with e3 e4
              subst e1
              subst e2
              subst e3
              subst e4
              rw [asSliceRef_eq h3, asSliceRef_eq h4] at h1
              exact ⟨l, asStruct_eq h1, bool_and_left h2, bool_and_right h2⟩

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

theorem lastPart_simple (a : AV) : a.lastPart.isSimple = true := by
  induction a <;> rfl

theorem isApart_eq {a : AV} (h : a.isApart = true) : a = .apart := by
  induction a with
  | apart => rfl
  | _ => injection h

/-! ## The state -/

/-- The slices of a zip. The frame may write none of the second if the first
one is mutable. -/
@[expose] def ZipOk (W : WriteSet) (m : MemoryState) (mu : Mutability)
    (w : IntWidth) (p : PtrVal) (len : UInt64) (w' : IntWidth) (q : PtrVal)
    (len' : UInt64) : Prop :=
  SliceTo m W (Mutability.beq mu .mut) w p len ∧ SliceTo m W false w' q len' ∧
    (mu = .mut → OffLimits W w' q len')

theorem ZipOk.ext {mu : Mutability} {w w' : IntWidth} {p q : PtrVal}
    {len len' : UInt64} (hE : MemExt W B m)
    (h : ZipOk W B mu w p len w' q len') : ZipOk W m mu w p len w' q len' :=
  ⟨h.1.ext hE, h.2.1.ext hE, h.2.2⟩

/-- The state that `a` describes. -/
theorem zip_inv {l : StructLayout} {mu : Mutability} {w w' : IntWidth}
    {s s' : Bool} {a : AV} {v : Val} (hf : a.isFree = true)
    (hz : zipOk mu a = true)
    (h : AVOk W B tys ls (.struct_ l [.ref mu (.slice (.int w s)),
      .ref .shared (.slice (.int w' s'))]) a v) :
    ∃ p len q len', v = .tuple [.slicePtr p len, .slicePtr q len'] ∧
      ZipOk W B mu w p len w' q len' := by
  exact match (h.free hf).struct_inv with
  | ⟨[], _, hF⟩ => hF.elim
  | ⟨[_], _, hF⟩ => hF.2.elim
  | ⟨_ :: _ :: _ :: _, _, hF⟩ => hF.2.2.elim
  | ⟨[x, y], he, hF⟩ => by
    subst he
    exact match hF.1.slice_ptr, hF.2.1.slice_ptr with
    | ⟨p, len, hx, hP⟩, ⟨q, len', hy, hQ⟩ => by
      subst hx
      subst hy
      refine ⟨p, len, q, len', rfl, hP, hQ, fun hm => ?_⟩
      subst hm
      have hA := isApart_eq (show a.isApart = true from hz)
      subst hA
      exact h.2.zip_inv

/-- The span of a slice. -/
@[expose] noncomputable def sliceSpan (mu : Mutability) (w : IntWidth)
    (p : PtrVal) (len : UInt64) : List Span :=
  match p.allocId with
  | some aid => [(Mutability.beq mu .mut, aid, p.offsetBytes.toNat,
      len.toNat * (intLayout w).size)]
  | none => []

theorem zip_spans (l : StructLayout) (mu : Mutability) (w w' : IntWidth)
    (s s' : Bool) (p q : PtrVal) (len len' : UInt64) :
    refAccessSpans (.struct_ l [.ref mu (.slice (.int w s)),
        .ref .shared (.slice (.int w' s'))])
        (.tuple [.slicePtr p len, .slicePtr q len']) =
      sliceSpan mu w p len ++ sliceSpan .shared w' q len' := by
  change (match layoutOfTyV2 (.int w s), p.allocId with
    | some lay, some aid => [(Mutability.beq mu .mut, aid,
        p.offsetBytes.toNat, len.toNat * lay.size)]
    | _, _ => []) ++ ((match layoutOfTyV2 (.int w' s'), q.allocId with
    | some lay, some aid => [(Mutability.beq .shared .mut, aid,
        q.offsetBytes.toNat, len'.toNat * lay.size)]
    | _, _ => []) ++ []) = _
  unfold sliceSpan
  rw [layout_int, layout_int]
  induction p.allocId <;> induction q.allocId <;> rfl

theorem ZipOk.disjoint {mu : Mutability} {w w' : IntWidth} {p q : PtrVal}
    {len len' : UInt64} (h : ZipOk W m mu w p len w' q len') :
    spansPairwiseDisjoint (sliceSpan mu w p len ++ sliceSpan .shared w' q len')
      = true := by
  unfold sliceSpan
  induction h1 : p.allocId with
  | none => induction q.allocId <;> rfl
  | some a =>
    induction h2 : q.allocId with
    | none => rfl
    | some b =>
      change (spanDisjoint (Mutability.beq mu .mut, a, p.offsetBytes.toNat,
        len.toNat * (intLayout w).size) (false, b, q.offsetBytes.toNat,
          len'.toNat * (intLayout w').size) && true && (true && true)) = true
      induction mu with
      | shared => rfl
      | «mut» =>
        have hD : spanDisjoint (Mutability.beq .mut .mut, a,
            p.offsetBytes.toNat, len.toNat * (intLayout w).size)
            (false, b, q.offsetBytes.toNat, len'.toNat * (intLayout w').size) =
              true := (h.2.2 rfl).disjoint h.1 h1 h2
        rw [hD]
        rfl

/-- The spans do not touch memory that is not part of the snapshot. -/
theorem ZipOk.ne_fresh {mu : Mutability} {w w' : IntWidth} {p q : PtrVal}
    {len len' : UInt64} {aid : AllocId} (h : ZipOk W B mu w p len w' q len')
    (hNew : look B aid = none) : ∀ sp, sp ∈ sliceSpan mu w p len ++
      sliceSpan .shared w' q len' → aid ≠ sp.2.1 := by
  have h1 := h.1.ne_fresh hNew
  have h2 := h.2.1.ne_fresh hNew
  unfold sliceSpan
  induction hp : p.allocId with
  | none =>
    induction hq : q.allocId with
    | none => intro sp hs; cases hs
    | some b =>
      intro sp hs
      cases hs with
      | head => exact h2 b hq
      | tail _ hs => cases hs
  | some a =>
    induction hq : q.allocId with
    | none =>
      intro sp hs
      cases hs with
      | head => exact h1 a hp
      | tail _ hs => cases hs
    | some b =>
      intro sp hs
      cases hs with
      | head => exact h1 a hp
      | tail _ hs =>
        cases hs with
        | head => exact h2 b hq
        | tail _ hs => cases hs

/-- The state passes the check for values that enter a call. -/
theorem zip_valid {l : StructLayout} {mu : Mutability} {w w' : IntWidth}
    {s s' : Bool} {p q : PtrVal} {len len' : UInt64}
    (hv : ValOk m W (.struct_ l [.ref mu (.slice (.int w s)),
      .ref .shared (.slice (.int w' s'))])
        (.tuple [.slicePtr p len, .slicePtr q len']))
    (hz : ZipOk W m mu w p len w' q len')
    (hR : isRetagTy (.struct_ l [.ref mu (.slice (.int w s)),
      .ref .shared (.slice (.int w' s'))]) = true) :
    tryPayloadValidV2 m (.struct_ l [.ref mu (.slice (.int w s)),
      .ref .shared (.slice (.int w' s'))])
        (.tuple [.slicePtr p len, .slicePtr q len']) = true := by
  unfold tryPayloadValidV2
  rw [hv.refsValid hR]
  change spansPairwiseDisjoint (refAccessSpans
    (.struct_ l [.ref mu (.slice (.int w s)),
      .ref .shared (.slice (.int w' s'))])
    (.tuple [.slicePtr p len, .slicePtr q len'])) = true
  rw [zip_spans]
  exact hz.disjoint

/-- What `next` computes from a valid state in the memory of a local. -/
theorem zipNext_value {l : StructLayout} {mu : Mutability} {w w' : IntWidth}
    {s s' : Bool} {aid : AllocId} {lay : LayoutData} {p q : PtrVal}
    {len len' : UInt64}
    (hLay : layoutOfTyV2 (.struct_ l [.ref mu (.slice (.int w s)),
      .ref .shared (.slice (.int w' s'))]) = some lay)
    (hS : isSliceIteratorState (.struct_ l [.ref mu (.slice (.int w s)),
      .ref .shared (.slice (.int w' s'))]) = true)
    (hR : isRetagTy (.struct_ l [.ref mu (.slice (.int w s)),
      .ref .shared (.slice (.int w' s'))]) = true)
    (hv : ValOk m W (.struct_ l [.ref mu (.slice (.int w s)),
      .ref .shared (.slice (.int w' s'))])
        (.tuple [.slicePtr p len, .slicePtr q len']))
    (hz : ZipOk W m mu w p len w' q len')
    (hNe : ∀ sp, sp ∈ sliceSpan mu w p len ++ sliceSpan .shared w' q len' →
      aid ≠ sp.2.1) :
    sliceNextValue m (.struct_ l [.ref mu (.slice (.int w s)),
        .ref .shared (.slice (.int w' s'))]) ⟨some aid, 0, .isize⟩
        (.tuple [.slicePtr p len, .slicePtr q len']) =
      match sliceIteratorTake m (.int w s) (.slicePtr p len) 1 false,
          sliceIteratorTake m (.int w' s') (.slicePtr q len') 1 false with
      | .error k, _ | _, .error k => .error k
      | .ok none, _ | _, .ok none =>
        .ok (.optionVal none, .tuple [.slicePtr p len, .slicePtr q len'])
      | .ok (some (x, a)), .ok (some (y, b)) =>
        .ok (.optionVal (some (.tuple [x, y])), .tuple [a, b]) := by
  have hSpans : spansPairwiseDisjoint (valueAccessSpansList m
      [.ref .mut (.struct_ l [.ref mu (.slice (.int w s)),
          .ref .shared (.slice (.int w' s'))]),
        .struct_ l [.ref mu (.slice (.int w s)),
          .ref .shared (.slice (.int w' s'))]]
      [.ptr ⟨some aid, 0, .isize⟩,
        .tuple [.slicePtr p len, .slicePtr q len']]) = true := by
    have hN : tyListHasNestedHeapHandleV2
        [.ref .mut (.struct_ l [.ref mu (.slice (.int w s)),
            .ref .shared (.slice (.int w' s'))]),
          .struct_ l [.ref mu (.slice (.int w s)),
            .ref .shared (.slice (.int w' s'))]] = false := by
      change (!isSliceIteratorState _ && _ || false || false || false) = false
      rw [hS]
      rfl
    unfold valueAccessSpansList
    rw [hN]
    change spansPairwiseDisjoint
      ((match layoutOfTyV2 (.struct_ l [.ref mu (.slice (.int w s)),
          .ref .shared (.slice (.int w' s'))]), some aid with
        | some lay, some aid => [(true, aid, (0 : UInt64).toNat, lay.size)]
        | _, _ => []) ++ (refAccessSpans
          (.struct_ l [.ref mu (.slice (.int w s)),
            .ref .shared (.slice (.int w' s'))])
          (.tuple [.slicePtr p len, .slicePtr q len']) ++ [])) = true
    rw [hLay, zip_spans, List.append_nil]
    change (spanDisjointWith (true, aid, (0 : UInt64).toNat, lay.size)
      (sliceSpan mu w p len ++ sliceSpan .shared w' q len') &&
        spansPairwiseDisjoint
          (sliceSpan mu w p len ++ sliceSpan .shared w' q len')) = true
    rw [disjointWith_of_ne hNe, hz.disjoint]
    rfl
  unfold sliceNextValue
  rw [hv.refsValid hR, hSpans]
  rfl

/-- A new state keeps the description. -/
theorem zip_state {l : StructLayout} {mu : Mutability} {w w' : IntWidth}
    {s s' : Bool} {a : AV} {p q : PtrVal} {len len' : UInt64}
    (hP : SliceTo B W (Mutability.beq mu .mut) w p len)
    (hQ : SliceTo B W false w' q len')
    (hO : a = .apart → OffLimits W w' q len') :
    AVOk W B tys ls (.struct_ l [.ref mu (.slice (.int w s)),
      .ref .shared (.slice (.int w' s'))]) a.lastPart
        (.tuple [.slicePtr p len, .slicePtr q len']) := by
  have hV : ValOk B W (.struct_ l [.ref mu (.slice (.int w s)),
      .ref .shared (.slice (.int w' s'))])
      (.tuple [.slicePtr p len, .slicePtr q len']) :=
    .struct_ ⟨.slice hP, .slice (mu := .shared) hQ, True.intro⟩
  induction a with
  | apart => exact ⟨hV, .zip (hO rfl)⟩
  | _ => exact hV

/-- One call of `next` on a zipped iterator in the memory of a local. -/
theorem zipNext_exec (h : FrameOk W B tys st ls m) {k : LocalId} {a : AV}
    {aid : AllocId} {l : StructLayout} {mu : Mutability} {w w' : IntWidth}
    {s s' : Bool} (hty : Trusted.MirSemantics.getElem? tys k =
      some (.struct_ l [.ref mu (.slice (.int w s)),
        .ref .shared (.slice (.int w' s'))]))
    (hst : Trusted.MirSemantics.getElem? st k = some (.cell a))
    (hz : zipOk mu a = true)
    (hB : isBorrowable (.struct_ l [.ref mu (.slice (.int w s)),
      .ref .shared (.slice (.int w' s'))]) = true)
    (hS : isSliceIteratorState (.struct_ l [.ref mu (.slice (.int w s)),
      .ref .shared (.slice (.int w' s'))]) = true)
    (hR : isRetagTy (.struct_ l [.ref mu (.slice (.int w s)),
      .ref .shared (.slice (.int w' s'))]) = true)
    (hl : Trusted.MirSemantics.getElem? ls k = some (.indirect ⟨aid, 0⟩)) :
    ∃ v m', execIteratorNext m (.struct_ l [.ref mu (.slice (.int w s)),
          .ref .shared (.slice (.int w' s'))]) ⟨some aid, 0, .isize⟩
        (sliceNextValue m (.struct_ l [.ref mu (.slice (.int w s)),
          .ref .shared (.slice (.int w' s'))]) ⟨some aid, 0, .isize⟩)
        (storeIndirectV2 m (.struct_ l [.ref mu (.slice (.int w s)),
          .ref .shared (.slice (.int w' s'))])) = .ok (v, m') ∧
      FrameOk W B tys (setSlot k (.cell a.lastPart) st) ls m' ∧
      ValOk B W (.option (.tuple [.ref mu (.int w s),
        .ref .shared (.int w' s')])) v := by
  have hFree : a.isFree = true := by
    exact match h.slot hty hst with
    | ⟨_, _, hs, _⟩ => by induction a <;> first | rfl | injection hs
  refine next_exec h hty hst hB (lastPart_simple a) hl
    (fun v lay hLay hNew hAV => ?_)
  exact match zip_inv hFree hz hAV with
  | ⟨p, len, q, len', hv, hZ⟩ => by
    subst hv
    have hStep := zipNext_value hLay hS hR (ValOk.ext h.ext (hAV.free hFree))
      (hZ.ext h.ext) (hZ.ne_fresh hNew)
    induction sliceTake_ok hZ.1 h.wf h.ext s with
    | inl hT =>
      induction sliceTake_ok hZ.2.1 h.wf h.ext s' with
      | inl hU =>
        rw [hT, hU] at hStep
        exact .inl ⟨hStep, hAV.lastPart hFree⟩
      | inr hU =>
        exact match hU with
        | ⟨_, _, _, hU, _⟩ => by
          rw [hT, hU] at hStep
          exact .inl ⟨hStep, hAV.lastPart hFree⟩
    | inr hT =>
      exact match hT with
      | ⟨b, tail, rest, hT, hp, hP, hRest, _⟩ => by
        induction sliceTake_ok hZ.2.1 h.wf h.ext s' with
        | inl hU =>
          rw [hT, hU] at hStep
          exact .inl ⟨hStep, hAV.lastPart hFree⟩
        | inr hU =>
          exact match hU with
          | ⟨b', tail', rest', hU, hq, hQ, hRest', hO⟩ => by
            rw [hT, hU] at hStep
            refine .inr ⟨_, _, hStep, .tuple ⟨.ref ⟨hZ.1.1, b, hp, hP⟩,
              .ref ⟨hZ.2.1.1, b', hq, hQ⟩, True.intro⟩,
              zip_state hRest hRest' (fun ha => ?_)⟩
            subst ha
            exact hO hAV.2.zip_inv

/-! ## Transfer -/

/-- Building the state of a zip. -/
theorem make_zip {l : StructLayout} {mu : Mutability} {w w' : IntWidth}
    {s s' : Bool} {p q : PtrVal} {len len' : UInt64}
    (hv : ValOk m W (.struct_ l [.ref mu (.slice (.int w s)),
      .ref .shared (.slice (.int w' s'))])
        (.tuple [.slicePtr p len, .slicePtr q len']))
    (hz : ZipOk W m mu w p len w' q len')
    (hS : isSliceIteratorState (.struct_ l [.ref mu (.slice (.int w s)),
      .ref .shared (.slice (.int w' s'))]) = true)
    (hR : isRetagTy (.struct_ l [.ref mu (.slice (.int w s)),
      .ref .shared (.slice (.int w' s'))]) = true) :
    makeSliceIterator m (.struct_ l [.ref mu (.slice (.int w s)),
        .ref .shared (.slice (.int w' s'))])
        [.ref mu (.slice (.int w s)), .ref .shared (.slice (.int w' s'))]
        [.slicePtr p len, .slicePtr q len'] =
      .ok (.tuple [.slicePtr p len, .slicePtr q len']) m := by
  unfold makeSliceIterator
  dsimp only
  rw [hS, mirTy_beq_refl, hv.check, zip_valid hv hz hR]
  rfl

theorem asSecond_inv {ty : MirTy} {w : IntWidth} {s : Bool}
    (h : asSecond ty = some (w, s)) :
    ty = .ref .shared (.slice (.int w s)) ∨
      ∃ l, ty = .struct_ l [.ref .shared (.slice (.int w s))] ∧
        isSliceIteratorState ty = true := by
  unfold asSecond at h
  induction h1 : asSliceRef ty with
  | some q =>
    rw [h1] at h
    exact match q, h1, h with
    | (.mut, _, _), _, h => by induction asCursor ty <;> injection h
    | (.shared, _, _), h1, h => by
      injection h with h
      injection h with e1 e2
      subst e1
      subst e2
      exact .inl (asSliceRef_eq h1)
  | none =>
    rw [h1] at h
    induction h2 : asCursor ty with
    | none => rw [h2] at h; injection h
    | some q =>
      rw [h2] at h
      exact match q, h2, h with
      | (.mut, _, _), _, h => by injection h
      | (.shared, _, _), h2, h => by
        injection h with h
        injection h with e1 e2
        subst e1
        subst e2
        exact match asCursor_inv h2 with
        | ⟨l, hT, hS, _⟩ => by exact .inr ⟨l, hT, hS⟩

/-- The slice that a described iterator over one slice still has. -/
theorem cursor_inv {l : StructLayout} {mu : Mutability} {w : IntWidth}
    {s : Bool} {v : Val}
    (h : ValOk B W (.struct_ l [.ref mu (.slice (.int w s))]) v) :
    ∃ p len, v = .tuple [.slicePtr p len] ∧
      SliceTo B W (Mutability.beq mu .mut) w p len := by
  exact match h.struct_inv with
  | ⟨[], _, hF⟩ => hF.elim
  | ⟨_ :: _ :: _, _, hF⟩ => hF.2.elim
  | ⟨[x], he, hF⟩ => by
    subst he
    exact match hF.1.slice_ptr with
    | ⟨p, len, hx, hP⟩ => by
      subst hx
      exact ⟨p, len, rfl, hP⟩

/-- `absSliceZip` is sound. -/
theorem absSliceZip_ok (h : FrameOk W B tys st ls m) {body : Body}
    {args : List (MirTy × AV)} {vs : List (MirTy × Val)} {dstTy : MirTy}
    {r : CoreRes} (ha : absSliceZip st args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body .sliceZip vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | [_], ha, _ => by injection ha
  | _ :: _ :: _ :: _, ha, _ => by injection ha
  | [(t1, a1), (t2, a2)], ha, hArgs => by
    exact match hArgs.two with
    | ⟨v1, v2, hvs, h1, h2⟩ => by
      subst hvs
      unfold absSliceZip at ha
      dsimp only at ha
      induction hc : asCursor t1 with
      | none => rw [hc] at ha; injection ha
      | some q1 =>
        induction hs2 : asSecond t2 with
        | none =>
          rw [hc, hs2] at ha
          exact match q1, ha with
          | (_, _, _), ha => by injection ha
        | some q2 =>
          induction hD : asStruct dstTy with
          | none =>
            rw [hc, hs2, hD] at ha
            exact match q1, q2, ha with
            | (_, _, _), (_, _), ha => by injection ha
          | some q3 =>
            exact match q1, q2, q3, hc, hs2, hD with
            | (mu, w, s), (w', s'), (l, fs), hc, hs2, hD => by
              rw [hc, hs2, hD] at ha
              dsimp only at ha
              induction hg : (a1.isFree && a2.isFree && zipOk mu a2 &&
                  MirTy.beqList fs [.ref mu (.slice (.int w s)),
                    .ref .shared (.slice (.int w' s'))] &&
                  (isSliceIteratorState dstTy && isRetagTy dstTy)) with
              | false => rw [hg] at ha; injection ha
              | true =>
                rw [hg] at ha
                injection ha with ha
                subst ha
                have g4 := bool_and_left hg
                have g3 := bool_and_left g4
                have g2 := bool_and_left g3
                have hFs := mirTy_beqList_sound _ _ (bool_and_right g4)
                subst hFs
                have hT := asStruct_eq hD
                subst hT
                have hS := bool_and_left (bool_and_right hg)
                have hR := bool_and_right (bool_and_right hg)
                have hz := bool_and_right g3
                exact match asCursor_inv hc with
                | ⟨l1, hT1, hS1, _⟩ => by
                  subst hT1
                  exact match cursor_inv (h1.free (bool_and_left g2)) with
                  | ⟨p, len, hv1, hP⟩ => by
                    subst hv1
                    have hFin : ∀ {q : PtrVal} {len' : UInt64},
                        SliceTo B W false w' q len' →
                        (a2 = .apart → OffLimits W w' q len') →
                        (∃ x, AVOk W B tys ls (.struct_ l
                            [.ref mu (.slice (.int w s)),
                              .ref .shared (.slice (.int w' s'))]) a2.lastPart
                            x ∧ x = .tuple [.slicePtr p len,
                              .slicePtr q len']) ∧
                          makeSliceIterator m (.struct_ l
                              [.ref mu (.slice (.int w s)),
                                .ref .shared (.slice (.int w' s'))])
                              [.ref mu (.slice (.int w s)),
                                .ref .shared (.slice (.int w' s'))]
                              [.slicePtr p len, .slicePtr q len'] =
                            .ok (.tuple [.slicePtr p len, .slicePtr q len'])
                              m := by
                      intro q len' hQ hO
                      have hA := zip_state (l := l) (tys := tys) (ls := ls)
                        (s := s) (s' := s') (a := a2) hP hQ hO
                      refine ⟨⟨_, hA, rfl⟩, ?_⟩
                      have hZ : ZipOk W B mu w p len w' q len' := by
                        refine ⟨hP, hQ, fun hm => ?_⟩
                        subst hm
                        exact hO (isApart_eq
                          (show a2.isApart = true from hz))
                      refine make_zip ?_ (hZ.ext h.ext) hS hR
                      refine ValOk.ext h.ext (hA.free ?_)
                      induction a2 <;> rfl
                    induction asSecond_inv hs2 with
                    | inl hT2 =>
                      subst hT2
                      exact match (h2.free (bool_and_right g2)).slice_ptr with
                      | ⟨q, len', hv2, hQ⟩ => by
                        subst hv2
                        exact match hFin hQ (fun ha => by
                            subst ha; exact h2.2.slice_inv) with
                        | ⟨⟨_, hA, he⟩, hE⟩ => by
                          subst he
                          refine .inr ⟨_, m, ?_, h, hA⟩
                          change (if !isSliceIteratorState (.struct_ l1
                              [.ref mu (.slice (.int w s))]) then
                            CoreCallOutcome.fault .unsupported else
                            makeSliceIterator m _ _ _) = _
                          rw [hS1]
                          exact hE
                    | inr hT2 =>
                      exact match hT2 with
                      | ⟨l2, hT2, hS2⟩ => by
                        subst hT2
                        exact match cursor_inv (h2.free (bool_and_right g2))
                          with
                        | ⟨q, len', hv2, hQ⟩ => by
                          subst hv2
                          exact match hFin hQ (fun ha => by
                              subst ha; exact h2.2.iter_inv) with
                          | ⟨⟨_, hA, he⟩, hE⟩ => by
                            subst he
                            refine .inr ⟨_, m, ?_, h, hA⟩
                            change (if !isSliceIteratorState (.struct_ l1
                                [.ref mu (.slice (.int w s))]) ||
                                !isSliceIteratorState (.struct_ l2
                                  [.ref .shared (.slice (.int w' s'))]) then
                              CoreCallOutcome.fault .unsupported else
                              makeSliceIterator m _ _ _) = _
                            rw [hS1, hS2]
                            exact hE

/-- `absZipIntoIter` is sound. -/
theorem absZipIntoIter_ok (h : FrameOk W B tys st ls m) {body : Body}
    {args : List (MirTy × AV)} {vs : List (MirTy × Val)} {dstTy : MirTy}
    {r : CoreRes} (ha : absZipIntoIter st args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body .sliceIntoIter vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | _ :: _ :: _, ha, _ => by injection ha
  | [(t1, a1)], ha, hArgs => by
    exact match hArgs.one with
    | ⟨v1, hvs, h1⟩ => by
      subst hvs
      unfold absZipIntoIter at ha
      dsimp only at ha
      induction hc : asZip t1 with
      | none => rw [hc] at ha; injection ha
      | some q =>
        exact match q, hc with
        | (mu, (w, s), w', s'), hc => by
          rw [hc] at ha
          dsimp only at ha
          induction hg : a1.isFree && zipOk mu a1 && MirTy.beq t1 dstTy with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            injection ha with ha
            subst ha
            have g1 := bool_and_left hg
            have hT := mirTy_beq_sound _ _ (bool_and_right hg)
            subst hT
            exact match asZip_inv hc with
            | ⟨l, hD, hS, hR⟩ => by
              subst hD
              have hFree := bool_and_left g1
              exact match zip_inv hFree (bool_and_right g1) h1 with
              | ⟨p, len, q, len', hv, hZ⟩ => by
                subst hv
                refine .inr ⟨_, m, ?_, h, h1.lastPart hFree⟩
                have hVal := zip_valid (ValOk.ext h.ext (h1.free hFree))
                  (hZ.ext h.ext) hR
                change (if !isSliceIteratorState _ || !MirTy.beq _ _ then
                    CoreCallOutcome.fault .unsupported
                  else if !tryPayloadValidV2 m _ _ then .fault .undefined
                  else .ok _ m) = _
                rw [hS, mirTy_beq_refl, hVal]
                rfl

/-- `absZipNext` is sound. -/
theorem absZipNext_ok (h : FrameOk W B tys st ls m) {body : Body}
    {args : List (MirTy × AV)} {vs : List (MirTy × Val)} {dstTy : MirTy}
    {r : CoreRes} (ha : absZipNext st args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body .sliceNext vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | (_, a1) :: _ :: _, ha, _ => by induction a1 <;> injection ha
  | [(t1, a1)], ha, hArgs => by
    induction a1 with
    | own k =>
      exact match hArgs.one with
      | ⟨v1, hvs, h1⟩ => by
        subst hvs
        unfold absZipNext at ha
        dsimp only at ha
        induction hr : asRef t1 with
        | none => rw [hr] at ha; injection ha
        | some q =>
          induction hst : Trusted.MirSemantics.getElem? st k with
          | none =>
            rw [hr, hst] at ha
            exact match q, ha with
            | (.shared, _), ha => by injection ha
            | (.mut, _), ha => by injection ha
          | some sl =>
            rw [hr, hst] at ha
            exact match q, hr, ha with
            | (.shared, pt), hr, ha => by induction sl <;> injection ha
            | (.mut, pt), hr, ha => by
              induction sl with
              | cell a =>
                dsimp only at ha
                induction hc : asZip pt with
                | none => rw [hc] at ha; injection ha
                | some q =>
                  exact match q, hc with
                  | (mu, (w, s), w', s'), hc => by
                    rw [hc] at ha
                    dsimp only at ha
                    induction hg : zipOk mu a && MirTy.beq dstTy (.option (.tuple
                        [.ref mu (.int w s), .ref .shared (.int w' s')])) with
                    | false => rw [hg] at ha; injection ha
                    | true =>
                      rw [hg] at ha
                      injection ha with ha
                      subst ha
                      have e1 := asRef_eq hr
                      have e2 := mirTy_beq_sound _ _ (bool_and_right hg)
                      subst e1
                      subst e2
                      exact match asZip_inv hc with
                      | ⟨l, hD, hS, hR⟩ => by
                        subst hD
                        exact match h1 with
                        | ⟨mu', pt, aid, ht, hB, hty, hl, hv⟩ => by
                          injection ht with _ ht
                          subst ht
                          subst hv
                          exact match zipNext_exec h hty hst
                            (bool_and_left hg) hB hS hR hl with
                          | ⟨v, m', hE, hF, hOk⟩ => by
                            refine .inr ⟨v, m', ?_, hF, hOk⟩
                            change (if !isSliceIteratorState _ ||
                                !MirTy.beq (.option _) (.option _) then
                                CoreCallOutcome.fault .unsupported
                              else CoreCallOutcome.ofExcept (execIteratorNext m
                                _ ⟨some aid, 0, .isize⟩ _ _)) = _
                            rw [hS, mirTy_beq_refl, hE]
                            rfl
              | _ => injection ha
    | _ => injection ha

end

end Anneal.AutoV2
