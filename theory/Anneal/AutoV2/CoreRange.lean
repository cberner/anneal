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
public import Anneal.AutoV2.Bytes
public import Anneal.MirWp.Reflection
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Region
public import Anneal.AutoV2.Leaves
public import Anneal.AutoV2.Buffer
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Cell
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Load
public import Anneal.AutoV2.Operand
public import Anneal.AutoV2.Args
public import Anneal.AutoV2.Borrow
public import Anneal.AutoV2.Scalar
public import Anneal.AutoV2.Aggregate
public import Anneal.AutoV2.CoreScalar
public import Anneal.AutoV2.Write
public import Anneal.AutoV2.Stmt

public section

/-!
# Iterating over `Range<usize>` (`Anneal.AutoV2.CoreRange`)

A `for` loop over a range keeps the range in a local, and `next` advances it
through `&mut`. The checker records only that the local still holds a range.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-! ## Decoding a range -/

/-- A range decodes only from sixteen initialized bytes. -/
theorem range_decode_inv {bs : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian (.range (.int .isize false)) bs =
      .ok (some v)) :
    (∃ s e, v = .range s e) ∧ bs.length = 16 ∧ isSliceAllInit bs = true := by
  rw [decode_range_eq] at h
  cases hl : Nat.beq bs.length 16 with
  | false => rw [hl] at h; injection h
  | true =>
    rw [hl] at h
    cases hi : initBytes? bs with
    | none => rw [hi] at h; injection h with h; injection h
    | some raw =>
      rw [hi] at h
      injection h with h
      injection h with h
      exact ⟨⟨_, _, h.symm⟩, nat_eq_of_beq hl, isSliceAllInit_of_initBytes? hi⟩

/-- Sixteen initialized bytes decode to a range. -/
theorem range_decode_ok {bs : List AllocByte} (hl : bs.length = 16)
    (hi : isSliceAllInit bs = true) :
    ∃ s e, decodeValV2 profileV2TargetEndian (.range (.int .isize false)) bs =
      .ok (some (.range s e)) := by
  have hS := initBytes_ok hi
  rw [decode_range_eq, hl]
  exact match hS with
  | ⟨raw, hr, _⟩ => by
    rw [hr]
    exact ⟨_, _, rfl⟩

/-! ## Transfer -/

/-- Transfer of `IntoIterator::into_iter` on a range. -/
@[expose] noncomputable def absRangeIntoIter (st : List AS)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, a1)] =>
    if a1.isFree && isRangeTy t1 && isRangeTy dstTy then
      some ⟨.any, st, false⟩
    else none
  | _ => none

/-- Transfer of `Iterator::next` on a range that a local holds. -/
@[expose] noncomputable def absRangeNext (st : List AS)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, .own k)] =>
    match asRef t1, asOption dstTy, Trusted.MirSemantics.getElem? st k with
    | some (.mut, pt), some t, some (.cell _) =>
      if isRangeTy pt && isUsize t then
        some ⟨.any, setSlot k (.cell .any) st, false⟩
      else none
    | _, _, _ => none
  | _ => none

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- `absRangeIntoIter` is sound. -/
theorem absRangeIntoIter_ok (h : FrameOk W B tys st ls m) {body : Body}
    {args : List (MirTy × AV)} {vs : List (MirTy × Val)}
    {dstTy : MirTy} {r : CoreRes} (ha : absRangeIntoIter st args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body .rangeIntoIter vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | _ :: _ :: _, ha, _ => by injection ha
  | [(t1, a1)], ha, hArgs => by
    exact match hArgs.one with
    | ⟨v1, hvs, h1⟩ => by
      subst hvs
      unfold absRangeIntoIter at ha
      dsimp only at ha
      cases hg : (a1.isFree && isRangeTy t1 && isRangeTy dstTy) with
      | false => rw [hg] at ha; injection ha
      | true =>
        rw [hg] at ha
        injection ha with ha
        subst ha
        have g1 := bool_and_left hg
        have e1 := isRangeTy_eq (bool_and_right g1)
        have e2 := isRangeTy_eq (bool_and_right hg)
        subst e1
        subst e2
        refine .inr ⟨v1, m, ?_, h, h1.free (bool_and_left g1)⟩
        change CoreCallOutcome.ofExcept
          (if isUsizeRangeIter (.range (.int .isize false)) &&
              MirTy.beq (.range (.int .isize false))
                (.range (.int .isize false)) then
            .ok (v1, m)
          else .error .unsupported) = _
        rw [mirTy_beq_refl]
        rfl

theorem iteratorUsize_ok (n : UInt64) :
    checkValV2 (iteratorUsize n.toNat) (.int .isize false) = true := by
  refine checkValV2_int rfl rfl ?_
  have h : truncateBits .isize (BitVec.ofNat 128 n.toNat) =
      BitVec.ofNat 128 n.toNat :=
    truncateBits_ofNat_of_lt .isize n.toBitVec.isLt
  change (truncateBits .isize (BitVec.ofNat 128 n.toNat) ==
    BitVec.ofNat 128 n.toNat) = true
  rw [h, beq_self_eq_true]

/-- An allocation that holds exactly one value loads as that value. -/
theorem load_whole {aid : AllocId} {al : Allocation} {lay : LayoutData}
    {ty : MirTy} {v : Val} (hal : look m aid = some al)
    (hLive : al.live = true) (hLay : layoutOfTyV2 ty = some lay)
    (hAl : al.alignLog2 = lay.alignLog2) (hLen : al.bytes.length = lay.size)
    (hDec : decodeValV2 profileV2TargetEndian ty al.bytes = .ok (some v)) :
    loadIndirectV2 m ty ⟨aid, 0⟩ = .ok (some v) := by
  unfold loadIndirectV2
  rw [hLay]
  dsimp only
  rw [readBytes_ok hal hLive (isAligned_zero hAl)
    (by rw [Nat.zero_add, hLen]; exact Nat.le_refl _)]
  have hAll : (al.bytes.drop 0).take lay.size = al.bytes := by
    rw [← hLen]
    exact take_length al.bytes
  rw [hAll]
  exact hDec

/-- One step of the range in a valid cell. -/
theorem rangeNext_exec (h : FrameOk W B tys st ls m) {k : LocalId}
    {a : AV} {aid : AllocId}
    (hty : Trusted.MirSemantics.getElem? tys k =
      some (.range (.int .isize false)))
    (hst : Trusted.MirSemantics.getElem? st k = some (.cell a))
    (hB : isBorrowable (.range (.int .isize false)) = true)
    (hl : Trusted.MirSemantics.getElem? ls k = some (.indirect ⟨aid, 0⟩)) :
    ∃ v m', execIteratorNext m (.range (.int .isize false))
        ⟨some aid, 0, .isize⟩ rangeIteratorNextValue
        (storeRangeProgress m (.range (.int .isize false))) = .ok (v, m') ∧
      FrameOk W B tys (setSlot k (.cell .any) st) ls m' ∧
      ValOk B W (.option (.int .isize false)) v := by
  have hV := own_refValid h .mut hty hst hB hl
  exact match h.slot hty hst with
  | ⟨sl, hl', hOk⟩ => by
    rw [hl] at hl'
    injection hl' with hl'
    subst hl'
    exact match hOk with
    | ⟨_, aid', al, lay, v, hsl, hal, hLive, hMut, hLay, hAl, hLen, hDec,
        _⟩ => by
      injection hsl with hsl
      injection hsl with hsl _
      subst hsl
      injection hLay with hLay
      subst hLay
      have hf : findAllocation aid m.allocations = some al := hal
      exact match range_decode_inv hDec with
      | ⟨⟨s, e, hv⟩, h16, hInit⟩ => by
        subst hv
        have hLoad := load_whole hal hLive rfl hAl hLen hDec
        have hNo : ∀ j o, j ≠ k → Trusted.MirSemantics.getElem? ls j ≠
            some (.indirect ⟨aid, o⟩) := fun j o hne hc =>
          hne (h.apart j k aid o 0 hc hl)
        have hSl : ∀ aid' o, LocalSlot.indirect ⟨aid, 0⟩ =
            .indirect ⟨aid', o⟩ → look B aid' = none ∧ ∀ j o', j ≠ k →
              Trusted.MirSemantics.getElem? ls j ≠
                some (.indirect ⟨aid', o'⟩) := fun aid' o he => by
          injection he with he
          injection he with he _
          subst he
          exact ⟨h.fresh k aid 0 hl, hNo⟩
        have hEnd : loadMutSwapEndpointV2 m (.range (.int .isize false))
            ⟨16, 3⟩ ⟨some aid, 0, .isize⟩ =
            .ok (some ⟨aid, 0⟩, .range s e) := by
          unfold loadMutSwapEndpointV2
          dsimp only
          rw [hf]
          dsimp only
          rw [hLive, hMut]
          change (match loadIndirectV2 m (.range (.int .isize false))
              ⟨aid, 0⟩ with
            | .error k => Except.error k
            | .ok none => Except.error FaultKind.undefined
            | .ok (some v) => Except.ok (some (⟨aid, 0⟩ : MemPlace), v)) = _
          rw [hLoad]
        have hNone : rangeIteratorNextValue (.range s e) =
            .ok (.optionVal none, .range s e) →
            execIteratorNext m (.range (.int .isize false))
              ⟨some aid, 0, .isize⟩ rangeIteratorNextValue
              (storeRangeProgress m (.range (.int .isize false))) =
              .ok (.optionVal none, m) := by
          intro hX
          unfold execIteratorNext
          rw [hV, show layoutOfTyV2 (.range (.int .isize false)) =
            some ⟨16, 3⟩ from rfl]
          dsimp only
          rw [hEnd]
          dsimp only
          rw [hX]
        have hSome : ∀ {x u : Val} {m1 : MemoryState},
            rangeIteratorNextValue (.range s e) =
              .ok (.optionVal (some x), u) →
            storeRangeProgress m (.range (.int .isize false)) ⟨aid, 0⟩ u =
              .ok m1 →
            execIteratorNext m (.range (.int .isize false))
              ⟨some aid, 0, .isize⟩ rangeIteratorNextValue
              (storeRangeProgress m (.range (.int .isize false))) =
              .ok (.optionVal (some x), m1) := by
          intro x u m1 hX hS
          unfold execIteratorNext
          rw [hV, show layoutOfTyV2 (.range (.int .isize false)) =
            some ⟨16, 3⟩ from rfl]
          dsimp only
          rw [hEnd]
          dsimp only
          rw [hX]
          dsimp only
          rw [hS]
        cases hlt : Nat.blt s.toNat e.toNat with
        | false =>
          have hX : rangeIteratorNextValue (.range s e) =
              .ok (.optionVal none, .range s e) := by
            change rangeNextValue false (.range s e) = _
            unfold rangeNextValue rangeIteratorStep
            dsimp only
            rw [hlt]
            rfl
          refine ⟨.optionVal none, m, hNone hX, ?_, .ofNone⟩
          exact h.step hty (setElem?_self hl) (.inl rfl) hSl
            ⟨rfl, aid, al, ⟨16, 3⟩, .range s e, rfl, hal, hLive, hMut, rfl,
              hAl, hLen, hDec, .plain rfl rfl⟩
        | true =>
          have hX : rangeIteratorNextValue (.range s e) =
              .ok (.optionVal (some (iteratorUsize s.toNat)),
                .range (UInt64.ofNat (s.toNat + 1))
                  (UInt64.ofNat e.toNat)) := by
            change rangeNextValue false (.range s e) = _
            unfold rangeNextValue rangeIteratorStep
            dsimp only
            rw [hlt]
            rfl
          exact match codec_int
                (iteratorUsize_ok (UInt64.ofNat (s.toNat + 1))) with
          | ⟨lay8, bs, hLay8, hEnc, hbs, hDec8⟩ => by
            injection hLay8 with hLay8
            subst hLay8
            have hbs8 : bs.length = 8 := hbs
            have hLen16 : al.bytes.length = 16 := h16
            exact match writeBytes_ok (bs := bs) h.wf hal hLive hMut
                (isAligned_zero (al := 3) hAl)
                (by rw [hbs8, hLen16]; decide) with
            | ⟨m1, hW, hOr⟩ => by
              have hStore : storeRangeProgress m (.range (.int .isize false))
                  ⟨aid, 0⟩ (.range (UInt64.ofNat (s.toNat + 1))
                    (UInt64.ofNat e.toNat)) = .ok m1 := by
                change storeIndirectV2 m (.int .isize false) ⟨aid, 0⟩
                  (iteratorUsize (UInt64.ofNat (s.toNat + 1)).toNat) = _
                unfold storeIndirectV2
                change (match encodeValV2 profileV2TargetEndian
                    (.int .isize false)
                    (iteratorUsize (UInt64.ofNat (s.toNat + 1)).toNat) with
                  | .error k => Except.error k
                  | .ok bytes => writeBytes m ⟨aid, 0⟩ 3 bytes) = _
                rw [hEnc]
                exact hW
              induction hOr with
              | inl hz =>
                rw [hbs8] at hz
                injection hz.1
              | inr hu =>
                have hEv := splice_evolves (w := fun _ => True) (a := al)
                  (off := 0) (bs := bs) (by rw [hbs8, hLen16]; decide)
                  (int_bytes_init m hbs hDec8) (fun _ _ => True.intro)
                have hLen' : (splice al 0 bs).bytes.length = 16 :=
                  hEv.len.trans hLen16
                have hInit' : isSliceAllInit (splice al 0 bs).bytes = true := by
                  have hW : ((splice al 0 bs).bytes.drop 0).take 16 =
                      (splice al 0 bs).bytes := by
                    rw [← hLen']
                    exact take_length _
                  rw [← hW]
                  refine (isSliceAllInit_window_iff _
                    (by rw [hLen']; decide)).mpr (fun i hi => ?_)
                  refine hEv.init ?_
                  have hW0 : (al.bytes.drop 0).take 16 = al.bytes := by
                    rw [← hLen16]
                    exact take_length _
                  rw [← hW0] at hInit
                  exact (isSliceAllInit_window_iff _
                    (by rw [hLen16]; decide)).mp hInit i hi
                exact match range_decode_ok (hEv.len.trans hLen16) hInit' with
                | ⟨s', e', hDec'⟩ => by
                  refine ⟨.optionVal (some (iteratorUsize s.toNat)), m1,
                    hSome hX hStore, ?_, ?_⟩
                  · refine h.step hty (setElem?_self hl)
                      (.inr ⟨aid, splice al 0 bs, hu, ?_, h.fresh k aid 0 hl,
                        hNo⟩) hSl
                      ⟨rfl, aid, splice al 0 bs, ⟨16, 3⟩, .range s' e', rfl,
                        hu.same, hLive, hMut, rfl, hAl,
                        hEv.len.trans hLen16, hDec', .plain rfl rfl⟩
                    rw [hEv.len]
                    exact (h.wf aid al hal).2
                  · exact .ofSome (valOk_of_copyData B W
                      (ty := .int .isize false) rfl (iteratorUsize_ok s))

/-- `absRangeNext` is sound. -/
theorem absRangeNext_ok (h : FrameOk W B tys st ls m) {body : Body}
    {args : List (MirTy × AV)} {vs : List (MirTy × Val)}
    {dstTy : MirTy} {r : CoreRes} (ha : absRangeNext st args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body .rangeNext vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | (_, a1) :: _ :: _, ha, _ => by cases a1 <;> injection ha
  | [(t1, a1)], ha, hArgs => by
    cases a1 with
    | own k =>
      exact match hArgs.one with
      | ⟨v1, hvs, h1⟩ => by
        subst hvs
        unfold absRangeNext at ha
        dsimp only at ha
        cases hr : asRef t1 with
        | none => rw [hr] at ha; injection ha
        | some q =>
          cases ho : asOption dstTy with
          | none =>
            rw [hr, ho] at ha
            exact match q, ha with
            | (.shared, _), ha => by injection ha
            | (.mut, _), ha => by injection ha
          | some t =>
            cases hst : Trusted.MirSemantics.getElem? st k with
            | none =>
              rw [hr, ho, hst] at ha
              exact match q, ha with
              | (.shared, _), ha => by injection ha
              | (.mut, _), ha => by injection ha
            | some s =>
              rw [hr, ho, hst] at ha
              exact match q, hr, ha with
              | (.shared, pt), hr, ha => by cases s <;> injection ha
              | (.mut, pt), hr, ha => by
                cases s with
                | cell a =>
                  dsimp only at ha
                  cases hg : (isRangeTy pt && isUsize t) with
                  | false => rw [hg] at ha; injection ha
                  | true =>
                    rw [hg] at ha
                    injection ha with ha
                    subst ha
                    have e1 := asRef_eq hr
                    have e2 := asOption_eq ho
                    have e3 := isRangeTy_eq (bool_and_left hg)
                    have e4 := isUsize_eq (bool_and_right hg)
                    subst e1
                    subst e2
                    subst e3
                    subst e4
                    exact match h1 with
                    | ⟨mu, pt, aid, ht, hB, hty, hl, hv⟩ => by
                      injection ht with _ ht
                      subst ht
                      subst hv
                      exact match rangeNext_exec h hty hst hB hl with
                      | ⟨v, m', hE, hF, hOk⟩ => by
                        refine .inr ⟨v, m', ?_, hF, hOk⟩
                        change CoreCallOutcome.ofExcept
                          (if isUsizeRangeIter (.range (.int .isize false)) &&
                              MirTy.beq (.option (.int .isize false))
                                (.option (.int .isize false)) then
                            execIteratorNext m (.range (.int .isize false))
                              ⟨some aid, 0, .isize⟩ rangeIteratorNextValue
                              (storeRangeProgress m
                                (.range (.int .isize false)))
                          else .error .unsupported) = _
                        rw [mirTy_beq_refl, hE]
                        rfl
                | _ => injection ha
    | _ => injection ha

end

end Anneal.AutoV2
