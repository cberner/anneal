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
public import Anneal.MirWp.Reflection
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Load
public import Anneal.AutoV2.Args
public import Anneal.AutoV2.Borrow
public import Anneal.AutoV2.Scalar
public import Anneal.AutoV2.ScalarRvalue
public import Anneal.AutoV2.Aggregate
public import Anneal.AutoV2.CoreScalar

public section

/-!
# Conversions (`Anneal.AutoV2.CoreConvert`)

`From` and `TryFrom` between integers, and `Result::unwrap`.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The field of a struct with one field. -/
@[expose] def asSingle : MirTy → Option MirTy
  | .struct_ _ [t] => some t
  | _ => none

theorem asSingle_eq {ty t : MirTy} (h : asSingle ty = some t) :
    ∃ l, ty = .struct_ l [t] := by
  cases ty with
  | struct_ l fs =>
    exact match fs, h with
    | [], h => by injection h
    | [x], h => by
      injection h with h
      subst h
      exact ⟨l, rfl⟩
    | _ :: _ :: _, h => by injection h
  | _ => injection h

/-- The payloads of an enum shaped like `Result`. -/
@[expose] def asResult : MirTy → Option (MirTy × MirTy)
  | .adtEnum _ [a, b] =>
    match asSingle a, asSingle b with
    | some o, some e => some (o, e)
    | _, _ => none
  | _ => none

theorem asResult_eq {ty o e : MirTy} (h : asResult ty = some (o, e)) :
    ∃ l l1 l2, ty = .adtEnum l [.struct_ l1 [o], .struct_ l2 [e]] := by
  cases ty with
  | adtEnum l vs =>
    exact match vs, h with
    | [], h => by injection h
    | [_], h => by injection h
    | _ :: _ :: _ :: _, h => by injection h
    | [a, b], h => by
      change (match asSingle a, asSingle b with
        | some o, some e => some (o, e)
        | _, _ => none) = _ at h
      cases ha : asSingle a with
      | none => rw [ha] at h; injection h
      | some x =>
        cases hb : asSingle b with
        | none => rw [ha, hb] at h; injection h
        | some y =>
          rw [ha, hb] at h
          injection h with h
          injection h with h1 h2
          subst h1
          subst h2
          exact match asSingle_eq ha, asSingle_eq hb with
          | ⟨l1, h1⟩, ⟨l2, h2⟩ => by
            subst h1
            subst h2
            exact ⟨l, l1, l2, rfl⟩
  | _ => injection h

/-- The type is a fieldless enum. -/
@[expose] def asEnum : MirTy → Option EnumTy
  | .enum e => some e
  | _ => none

theorem asEnum_eq {ty : MirTy} {e : EnumTy} (h : asEnum ty = some e) :
    ty = .enum e := by
  cases ty with
  | enum e' => injection h with h; subst h; rfl
  | _ => injection h

/-- The enum that `TryFromIntError` wraps. -/
@[expose] noncomputable def asIntError (ty : MirTy) : Option EnumTy :=
  match asSingle ty with
  | some t =>
    match asEnum t with
    | some e =>
      if enumAdmitted e &&
          Trusted.MirAst.natListBeq e.discriminants [0, 1, 2, 3, 4, 5] then
        some e
      else none
    | none => none
  | none => none

theorem asIntError_eq {ty : MirTy} {e : EnumTy}
    (h : asIntError ty = some e) :
    ∃ l, ty = .struct_ l [.enum e] ∧ enumAdmitted e = true ∧
      Trusted.MirAst.natListBeq e.discriminants [0, 1, 2, 3, 4, 5] = true := by
  unfold asIntError at h
  cases h1 : asSingle ty with
  | none => rw [h1] at h; injection h
  | some t =>
    rw [h1] at h
    dsimp only at h
    cases h2 : asEnum t with
    | none => rw [h2] at h; injection h
    | some e' =>
      rw [h2] at h
      dsimp only at h
      cases h3 : (enumAdmitted e' &&
          Trusted.MirAst.natListBeq e'.discriminants [0, 1, 2, 3, 4, 5]) with
      | false => rw [h3] at h; injection h
      | true =>
        rw [h3] at h
        injection h with h
        subst h
        exact match asSingle_eq h1 with
        | ⟨l, hl⟩ => by
          subst hl
          have := asEnum_eq h2
          subst this
          exact ⟨l, rfl, bool_and_left h3, bool_and_right h3⟩

/-- Transfer of `From::from` between integers, a cast that keeps every value. -/
@[expose] noncomputable def absIntFrom (st : List AS) (sw : IntWidth)
    (ss : Bool) (dw : IntWidth) (ds : Bool) (args : List (MirTy × AV))
    (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, a1)] =>
    if isIntOf sw ss t1 && isIntOf dw ds dstTy &&
        intFromPairAdmitted sw ss dw ds then
      some ⟨castAV (.int sw ss) (.int dw ds) a1, st, false⟩
    else none
  | _ => none

/-- Transfer of `TryFrom::try_from` between integers. -/
@[expose] noncomputable def absIntTryFrom (st : List AS) (sw : IntWidth)
    (ss : Bool) (dw : IntWidth) (ds : Bool) (args : List (MirTy × AV))
    (dstTy : MirTy) : Option CoreRes :=
  match args, asResult dstTy with
  | [(t1, _)], some (o, e) =>
    if isIntOf sw ss t1 && isIntOf dw ds o && (asIntError e).isSome &&
        intTryFromPairAdmitted sw ss dw ds then
      some ⟨.any, st, false⟩
    else none
  | _, _ => none

/-- Transfer of `Result::unwrap` with an integer payload. -/
@[expose] noncomputable def absResultUnwrap (st : List AS) (okTy errTy : MirTy)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, a1)] =>
    match asResult t1 with
    | some (o, e) =>
      if a1.isFree && MirTy.beq o okTy && MirTy.beq e errTy &&
          MirTy.beq okTy dstTy && (asInt okTy).isSome &&
          isSupportedV2DataTy okTy && isSupportedV2DataTy errTy then
        some ⟨.any, st, true⟩
      else none
    | none => none
  | _ => none

theorem natListBeq_length : ∀ {xs ys : List Nat},
    Trusted.MirAst.natListBeq xs ys = true → xs.length = ys.length
  | [], [], _ => rfl
  | [], _ :: _, h => by injection h
  | _ :: _, [], h => by injection h
  | _ :: xs, _ :: ys, h =>
    congrArg (· + 1) (natListBeq_length (bool_and_right h))

/-- Values of an enum shaped like `Result`. -/
theorem result_val_inv {l l1 l2 : _} {o e : MirTy} {v : Val}
    (h : checkValV2 v (.adtEnum l [.struct_ l1 [o], .struct_ l2 [e]]) = true) :
    (∃ x, v = .adtVal 0 (.tuple [x]) ∧ checkValV2 x o = true) ∨
      ∃ x, v = .adtVal 1 (.tuple [x]) ∧ checkValV2 x e = true := by
  have hOne : ∀ {p : Val} {l' : StructLayout} {t : MirTy},
      checkValV2 p (.struct_ l' [t]) = true →
      ∃ x, p = .tuple [x] ∧ checkValV2 x t = true := by
    intro p l' t hp
    exact match tuple_val_inv hp with
    | ⟨vs, hv, hc⟩ => by
      subst hv
      exact match vs, hc with
      | [], hc => by injection hc
      | [x], hc => by exact ⟨x, rfl, bool_and_left hc⟩
      | _ :: _ :: _, hc => by
        have := bool_and_right hc
        injection this
  cases v with
  | adtVal i p =>
    exact match i, h with
    | 0, h => by
      exact match hOne h with
      | ⟨x, hp, hx⟩ => by subst hp; exact .inl ⟨x, rfl, hx⟩
    | 1, h => by
      exact match hOne h with
      | ⟨x, hp, hx⟩ => by subst hp; exact .inr ⟨x, rfl, hx⟩
    | _ + 2, h => by injection h
  | boxPtr p l => cases l <;> injection h
  | optionVal o => cases o <;> injection h
  | _ => injection h

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- `absResultUnwrap` is sound. -/
theorem absResultUnwrap_ok (h : FrameOk W B tys st ls m) {body : Body}
    {okTy errTy : MirTy} {args : List (MirTy × AV)} {vs : List (MirTy × Val)}
    {dstTy : MirTy} {r : CoreRes}
    (ha : absResultUnwrap st okTy errTy args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body (.resultUnwrap okTy errTy) vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | _ :: _ :: _, ha, _ => by injection ha
  | [(t1, a1)], ha, hArgs => by
    exact match hArgs.one with
    | ⟨v1, hvs, h1⟩ => by
      subst hvs
      unfold absResultUnwrap at ha
      dsimp only at ha
      cases ht : asResult t1 with
      | none => rw [ht] at ha; injection ha
      | some q =>
        exact match q, ht with
        | (o, e), ht => by
          rw [ht] at ha
          dsimp only at ha
          cases hg : (a1.isFree && MirTy.beq o okTy && MirTy.beq e errTy &&
              MirTy.beq okTy dstTy && (asInt okTy).isSome &&
              isSupportedV2DataTy okTy && isSupportedV2DataTy errTy) with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            injection ha with ha
            subst ha
            have hSe := bool_and_right hg
            have g6 := bool_and_left hg
            have hSo := bool_and_right g6
            have g5 := bool_and_left g6
            have hInt := bool_and_right g5
            have g4 := bool_and_left g5
            have e3 := mirTy_beq_sound _ _ (bool_and_right g4)
            have g3 := bool_and_left g4
            have e2 := mirTy_beq_sound _ _ (bool_and_right g3)
            have e1 := mirTy_beq_sound _ _ (bool_and_right (bool_and_left g3))
            subst e1
            subst e2
            subst e3
            exact match asResult_eq ht, isSome_inv hInt with
            | ⟨l, l1, l2, hT⟩, ⟨w, s, hO⟩ => by
              subst hT
              subst hO
              induction result_val_inv h1.check with
              | inl hv =>
                exact match hv with
                | ⟨x, hv, hx⟩ => by
                  subst hv
                  have hOk : ValOk B W (.int w s) x :=
                    valOk_of_copyData B W rfl hx
                  have hRefs : refsValidInMem m (.int w s) x = true :=
                    (ValOk.ext h.ext hOk).refsValid rfl
                  have hE0 : coreExec body m (.resultUnwrap (.int w s) e)
                      [(.adtEnum l [.struct_ l1 [.int w s], .struct_ l2 [e]],
                        .adtVal 0 (.tuple [x]))] (.int w s) =
                      (if !(MirTy.beq (.int w s) (.int w s) &&
                            MirTy.beq e e) ||
                          !MirTy.beq (.int w s) (.int w s) ||
                          !(isSupportedV2DataTy (.int w s) ||
                            isSharedArrayRefTyV2 (.int w s)) ||
                          !isSupportedV2DataTy e then
                        CoreCallOutcome.fault .unsupported
                      else if !checkValV2 x (.int w s) ||
                          !refsValidInMem m (.int w s) x then
                        .fault .undefined
                      else .ok x m) := rfl
                  rw [mirTy_beq_refl, mirTy_beq_refl, hSo, hSe] at hE0
                  rw [hx, hRefs] at hE0
                  exact .inr ⟨x, m, hE0, h, hOk⟩
              | inr hv =>
                exact match hv with
                | ⟨x, hv, hx⟩ => by
                  subst hv
                  have hE1 : coreExec body m (.resultUnwrap (.int w s) e)
                      [(.adtEnum l [.struct_ l1 [.int w s], .struct_ l2 [e]],
                        .adtVal 1 (.tuple [x]))] (.int w s) =
                      (if !(MirTy.beq (.int w s) (.int w s) &&
                            MirTy.beq e e) ||
                          !MirTy.beq (.int w s) (.int w s) ||
                          !(isSupportedV2DataTy (.int w s) ||
                            isSharedArrayRefTyV2 (.int w s)) ||
                          !isSupportedV2DataTy e then
                        CoreCallOutcome.fault .unsupported
                      else if !checkValV2 x e then .fault .undefined
                      else .panicked) := rfl
                  rw [mirTy_beq_refl, mirTy_beq_refl, hSo, hSe] at hE1
                  rw [hx] at hE1
                  exact .inl ⟨rfl, hE1⟩

/-- `absIntFrom` is sound. -/
theorem absIntFrom_ok (h : FrameOk W B tys st ls m) {body : Body}
    {sw dw : IntWidth} {ss ds : Bool} {args : List (MirTy × AV)}
    {vs : List (MirTy × Val)} {dstTy : MirTy} {r : CoreRes}
    (ha : absIntFrom st sw ss dw ds args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body (.intFrom sw ss dw ds) vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | _ :: _ :: _, ha, _ => by injection ha
  | [(t1, a1)], ha, hArgs => by
    exact match hArgs.one with
    | ⟨v1, hvs, h1⟩ => by
      subst hvs
      unfold absIntFrom at ha
      dsimp only at ha
      cases hg : (isIntOf sw ss t1 && isIntOf dw ds dstTy &&
          intFromPairAdmitted sw ss dw ds) with
      | false => rw [hg] at ha; injection ha
      | true =>
        rw [hg] at ha
        injection ha with ha
        subst ha
        have e1 := isIntOf_eq (bool_and_left (bool_and_left hg))
        have e2 := isIntOf_eq (bool_and_right (bool_and_left hg))
        subst e1
        subst e2
        exact match int_check_inv h1.check, castAV_ok (w := dw) ds h1 with
        | ⟨b, hv, _⟩, ⟨v, hE, hA⟩ => by
          subst hv
          have hX : coreExec body m (.intFrom sw ss dw ds)
              [(.int sw ss, .scalar ⟨sw, ss, b⟩)] (.int dw ds) =
              match (if !intFromPairAdmitted sw ss dw ds ||
                  !IntWidth.beq sw sw || !IntWidth.beq sw sw ||
                  ss != ss || ss != ss ||
                  !MirTy.beq (.int dw ds) (.int dw ds) then
                Except.error FaultKind.unsupported
              else evalIntToIntCast (.scalar ⟨sw, ss, b⟩) (.int dw ds)) with
              | .ok v => CoreCallOutcome.ok v m
              | .error k => .fault k := rfl
          refine .inr ⟨v, m, hX.trans ?_, h, hA⟩
          rw [bool_and_right hg, beq_self_int, mirTy_beq_refl, hE]
          cases ss <;> rfl

/-- `absIntTryFrom` is sound. -/
theorem absIntTryFrom_ok (h : FrameOk W B tys st ls m) {body : Body}
    {sw dw : IntWidth} {ss ds : Bool} {args : List (MirTy × AV)}
    {vs : List (MirTy × Val)} {dstTy : MirTy} {r : CoreRes}
    (ha : absIntTryFrom st sw ss dw ds args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body (.intTryFrom sw ss dw ds) vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | _ :: _ :: _, ha, _ => by injection ha
  | [(t1, a1)], ha, hArgs => by
    exact match hArgs.one with
    | ⟨v1, hvs, h1⟩ => by
      subst hvs
      unfold absIntTryFrom at ha
      cases ht : asResult dstTy with
      | none => rw [ht] at ha; injection ha
      | some q =>
        exact match q, ht with
        | (o, e), ht => by
          rw [ht] at ha
          dsimp only at ha
          cases hg : (isIntOf sw ss t1 && isIntOf dw ds o &&
              (asIntError e).isSome && intTryFromPairAdmitted sw ss dw ds) with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            injection ha with ha
            subst ha
            have hPair := bool_and_right hg
            have g3 := bool_and_left hg
            have g2 := bool_and_left g3
            have e1 := isIntOf_eq (bool_and_left g2)
            have e2 := isIntOf_eq (bool_and_right g2)
            subst e1
            subst e2
            have hSome : ∃ ety, asIntError e = some ety := by
              have hS := bool_and_right g3
              cases hO : asIntError e with
              | none => rw [hO] at hS; injection hS
              | some ety => exact ⟨ety, rfl⟩
            exact match asResult_eq ht, hSome with
            | ⟨l, l1, l2, hT⟩, ⟨ety, hO⟩ => by
              subst hT
              exact match asIntError_eq hO, int_check_inv h1.check with
              | ⟨l3, he, hAdm, hDs⟩, ⟨b, hv, hw⟩ => by
                subst he
                subst hv
                have hWf : ScalarVal.wf ⟨sw, ss, b⟩ = true := by
                  unfold ScalarVal.wf
                  rw [hw]
                  exact beq_self_eq_true b
                have hLen : ety.discriminants.length = 6 :=
                  natListBeq_length hDs
                have hErr : ∀ i, Nat.blt i 6 = true →
                    AVOk W B tys ls (.adtEnum l [.struct_ l1 [.int dw ds],
                      .struct_ l2 [.struct_ l3 [.enum ety]]]) .any
                      (.adtVal 1 (.tuple [.tuple [.enumVal ety i]])) := by
                  intro i hi
                  refine .plain rfl ?_
                  have hc : checkVal (.enumVal ety i) (.enum ety) = true := by
                    unfold checkVal Val.ty?
                    dsimp only
                    rw [hAdm, hLen, hi]
                    exact mirTy_beq_refl _
                  change ((checkVal (.enumVal ety i) (.enum ety) && true) &&
                    true) = true
                  rw [hc]
                  rfl
                have hX : execIntTryFrom sw ss dw ds
                    [(.int sw ss, .scalar ⟨sw, ss, b⟩)]
                    (.adtEnum l [.struct_ l1 [.int dw ds],
                      .struct_ l2 [.struct_ l3 [.enum ety]]]) =
                    (if !intTryFromPairAdmitted sw ss dw ds ||
                        !IntWidth.beq sw sw || ss != ss ||
                        !IntWidth.beq sw sw || ss != ss ||
                        !ScalarVal.wf ⟨sw, ss, b⟩ ||
                        !IntWidth.beq dw dw || ds != ds ||
                        !enumAdmitted ety ||
                        !Trusted.MirAst.natListBeq ety.discriminants
                          [0, 1, 2, 3, 4, 5] then
                      Except.error FaultKind.unsupported
                    else if decide (decodeScalar ⟨sw, ss, b⟩ <
                        (if ds then signedMinInt dw else 0)) then
                      .ok (Val.adtVal 1 (.tuple [.tuple [.enumVal ety 3]]))
                    else if decide ((if ds then signedMaxInt dw
                        else unsignedMaxInt dw) <
                        decodeScalar ⟨sw, ss, b⟩) then
                      .ok (.adtVal 1 (.tuple [.tuple [.enumVal ety 2]]))
                    else
                      match evalIntToIntCast (.scalar ⟨sw, ss, b⟩)
                          (.int dw ds) with
                      | .ok v => .ok (.adtVal 0 (.tuple [v]))
                      | .error k => .error k) := rfl
                have hCast : ∃ x, evalIntToIntCast (.scalar ⟨sw, ss, b⟩)
                    (.int dw ds) =
                    .ok (.scalar ⟨dw, ds, truncateBits dw x⟩) := by
                  cases ss <;> exact ⟨_, rfl⟩
                have hE : coreExec body m (.intTryFrom sw ss dw ds)
                    [(.int sw ss, .scalar ⟨sw, ss, b⟩)]
                    (.adtEnum l [.struct_ l1 [.int dw ds],
                      .struct_ l2 [.struct_ l3 [.enum ety]]]) =
                    match execIntTryFrom sw ss dw ds
                        [(.int sw ss, .scalar ⟨sw, ss, b⟩)]
                        (.adtEnum l [.struct_ l1 [.int dw ds],
                          .struct_ l2 [.struct_ l3 [.enum ety]]]) with
                    | .ok v => CoreCallOutcome.ok v m
                    | .error k => .fault k := rfl
                rw [hX] at hE
                have hNe : ∀ x : Bool, (x != x) = false := by
                  intro x; cases x <;> rfl
                exact match hCast with
                | ⟨x, hx⟩ => by
                  rw [hPair, beq_self_width, beq_self_width, hNe, hNe, hWf,
                    hAdm, hDs, hx] at hE
                  cases hd1 : decide (decodeScalar ⟨sw, ss, b⟩ <
                      (if ds then signedMinInt dw else 0)) with
                  | true =>
                    rw [hd1] at hE
                    exact .inr ⟨_, m, hE, h, hErr 3 rfl⟩
                  | false =>
                    rw [hd1] at hE
                    cases hd2 : decide ((if ds then signedMaxInt dw
                        else unsignedMaxInt dw) <
                        decodeScalar ⟨sw, ss, b⟩) with
                    | true =>
                      rw [hd2] at hE
                      exact .inr ⟨_, m, hE, h, hErr 2 rfl⟩
                    | false =>
                      rw [hd2] at hE
                      refine .inr ⟨_, m, hE, h, .plain rfl ?_⟩
                      change (checkValV2 (.scalar ⟨dw, ds, truncateBits dw x⟩)
                        (.int dw ds) && true) = true
                      rw [check_trunc]
                      rfl

end

end Anneal.AutoV2
