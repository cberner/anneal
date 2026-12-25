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
public import Init.Data.Nat.Div.Basic
public import Init.Data.Int.Basic
public import Init.Data.BitVec.BasicAux
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Anneal.Framework.StepWp
public import Anneal.MirWp
public import Anneal.MirTotal.Ops
public import Anneal.MirTotal.StepCore
public import Anneal.PureLift.BvLin

public section

namespace Anneal.MirSymExec

open Trusted.MirAst Trusted.MirSemantics Anneal.Framework.StepWp Anneal.MirWp
open Anneal.MirTotal Anneal.PureLift.BvLin

/-!
# Exact depth-bounded `MirTy` equality (`mirTyEqExact`) and `symCheckVal`. (`Anneal.MirSymExec.TyEq`)
-/

/-! ## Part I: Exact Depth-Bounded `MirTy` Equality -/

/-- Elementwise comparison over `List MirTy` returning `none` if any pair
exceeds the element comparison's nesting budget. -/
@[expose] noncomputable def mirTyListEqExact (elemEq : MirTy → MirTy → Option Bool)
    (fs1 fs2 : List MirTy) : Option Bool :=
  List.foldr
    (fun (x : MirTy) (ih : List MirTy → Option Bool) (ys : List MirTy) =>
      match ys with
      | [] => some false
      | y :: tl =>
        match elemEq x y with
        | none => none
        | some false => some false
        | some true => ih tl)
    (fun ys => match ys with | [] => some true | _ :: _ => some false)
    fs1 fs2

private theorem mirTyListEqExact_eq
    (elemEq : MirTy → MirTy → Option Bool)
    (hElem : ∀ a b r, elemEq a b = some r → r = MirTy.beq a b) :
    ∀ (fs1 fs2 : List MirTy) (r : Bool),
      mirTyListEqExact elemEq fs1 fs2 = some r → r = MirTy.beqList fs1 fs2
  | [], [], r, h => by
    cases h
    rfl
  | [], _ :: _, r, h => by
    cases h
    rfl
  | _ :: _, [], r, h => by
    cases h
    rfl
  | x :: xs, y :: ys, r, h => by
    change (match elemEq x y with
      | none => none
      | some false => some false
      | some true => mirTyListEqExact elemEq xs ys) = some r at h
    change r = (MirTy.beq x y && MirTy.beqList xs ys)
    cases hE : elemEq x y with
    | none => rw [hE] at h; cases h
    | some b =>
      rw [hE] at h
      have hB := hElem x y b hE
      rw [← hB]
      cases b with
      | false =>
        cases h
        rfl
      | true =>
        exact mirTyListEqExact_eq elemEq hElem xs ys r h

/-- Tag class for flat non-sparse structural equality on `MirTy`. -/
inductive MirTyEqKind where
  | leaf
  | int
  | enum_
  | natId
  | sub1
  | mutSub1
  | natSub1
  | tuple_
  | struct_
  | opaqueComposite

/-- Linear head projection of `MirTy` avoiding quadratic `_sparseCasesOn`
match splitters in `mirTyEqExact`. -/
structure MirTyHead where
  tag : Nat
  kind : MirTyEqKind
  w : IntWidth := .i8
  b : Bool := false
  n : Nat := 0
  m : Mutability := .shared
  e : Option EnumTy := none
  sl : Option StructLayout := none
  sub1 : Option MirTy := none
  subs : List MirTy := []

/-- Project a `MirTy` to its flat head representation in a single exhaustive
match (zero `_sparseCasesOn` helpers). -/
@[expose] def mirTyToHead : MirTy → MirTyHead
  | .bool => { tag := 0, kind := .leaf }
  | .int w s => { tag := 1, kind := .int, w := w, b := s }
  | .unit => { tag := 2, kind := .leaf }
  | .never => { tag := 3, kind := .leaf }
  | .char => { tag := 4, kind := .leaf }
  | .ordering => { tag := 5, kind := .leaf }
  | .enum e => { tag := 6, kind := .enum_, e := some e }
  | .tuple fs => { tag := 7, kind := .tuple_, subs := fs }
  | .ref m p => { tag := 8, kind := .mutSub1, m := m, sub1 := some p }
  | .rawPtr m p => { tag := 9, kind := .mutSub1, m := m, sub1 := some p }
  | .slice e => { tag := 10, kind := .sub1, sub1 := some e }
  | .str => { tag := 11, kind := .leaf }
  | .array _ _ => { tag := 12, kind := .opaqueComposite }
  | .rangeTo e => { tag := 13, kind := .sub1, sub1 := some e }
  | .rangeFrom e => { tag := 14, kind := .sub1, sub1 := some e }
  | .range e => { tag := 15, kind := .sub1, sub1 := some e }
  | .option e => { tag := 16, kind := .sub1, sub1 := some e }
  | .vec e => { tag := 17, kind := .sub1, sub1 := some e }
  | .box e => { tag := 18, kind := .sub1, sub1 := some e }
  | .struct_ l fs => { tag := 19, kind := .struct_, sl := some l, subs := fs }
  | .union_ _ _ => { tag := 30, kind := .opaqueComposite }
  | .recAdt i d => { tag := 20, kind := .natSub1, n := i, sub1 := some d }
  | .recSelf i => { tag := 21, kind := .natId, n := i }
  | .adtEnum _ _ => { tag := 22, kind := .opaqueComposite }
  | .nonZero _ _ => { tag := 23, kind := .opaqueComposite }
  | .float _ => { tag := 24, kind := .opaqueComposite }
  | .dynTrait t => { tag := 25, kind := .natId, n := t }
  | .dynMetadata t => { tag := 26, kind := .natId, n := t }
  | .fmtFormatter => { tag := 27, kind := .leaf }
  | .fnDef i => { tag := 28, kind := .natId, n := i }
  | .fnPtr i => { tag := 29, kind := .natId, n := i }
  | .simd _ _ _ => { tag := 31, kind := .opaqueComposite }
  | .unsafeCell _ => { tag := 33, kind := .opaqueComposite }
  | .atomic _ => { tag := 34, kind := .opaqueComposite }
  | .opaqueBoxedError => { tag := 35, kind := .leaf }
  | .opaquePanicLocation => { tag := 36, kind := .leaf }
  | .opaqueHandle l => { tag := 37, kind := .struct_, sl := some l }
  | .unsupported => { tag := 32, kind := .leaf }

/-- Kernel-reducible structural equality on `MirTy` via `@Nat.rec`. The
comparison returns `none` for opaque composites with matching tags or when
there is no fuel for another composite layer, including a struct layout
comparison for an opaque handle. -/
@[expose] noncomputable def mirTyEqExact (fuel : Nat) (a b : MirTy) : Option Bool :=
  @Nat.rec (fun _ => MirTy → MirTy → Option Bool)
    (fun x y =>
      let hx := mirTyToHead x
      let hy := mirTyToHead y
      match Nat.beq hx.tag hy.tag with
      | false => some false
      | true =>
        match hx.kind with
        | .leaf => some true
        | .int => some (intWidthBeqComp hx.w hy.w && boolBeqComp hx.b hy.b)
        | .enum_ =>
          match hx.e, hy.e with
          | some e1, some e2 => some (enumTyBeqComp e1 e2)
          | _, _ => some false
        | .natId => some (Nat.beq hx.n hy.n)
        | .sub1 | .mutSub1 | .natSub1 | .tuple_ | .struct_ | .opaqueComposite =>
          none)
    (fun _ ih x y =>
      let hx := mirTyToHead x
      let hy := mirTyToHead y
      match Nat.beq hx.tag hy.tag with
      | false => some false
      | true =>
        match hx.kind with
        | .leaf => some true
        | .int => some (intWidthBeqComp hx.w hy.w && boolBeqComp hx.b hy.b)
        | .enum_ =>
          match hx.e, hy.e with
          | some e1, some e2 => some (enumTyBeqComp e1 e2)
          | _, _ => some false
        | .natId => some (Nat.beq hx.n hy.n)
        | .sub1 =>
          match hx.sub1, hy.sub1 with
          | some p1, some p2 => ih p1 p2
          | _, _ => some false
        | .mutSub1 =>
          if mutabilityBeqComp hx.m hy.m then
            match hx.sub1, hy.sub1 with
            | some p1, some p2 => ih p1 p2
            | _, _ => some false
          else some false
        | .natSub1 =>
          if Nat.beq hx.n hy.n then
            match hx.sub1, hy.sub1 with
            | some d1, some d2 => ih d1 d2
            | _, _ => some false
          else some false
        | .tuple_ => mirTyListEqExact ih hx.subs hy.subs
        | .struct_ =>
          match hx.sl, hy.sl with
          | some l1, some l2 =>
            if structLayoutBeqComp l1 l2 then mirTyListEqExact ih hx.subs hy.subs
            else some false
          | _, _ => some false
        | .opaqueComposite => none)
    fuel a b

/-- Types with different head tags are unequal. -/
private theorem mirTy_beq_of_tag_ne {a b : MirTy}
    (hT : Nat.beq (mirTyToHead a).tag (mirTyToHead b).tag = false) :
    false = MirTy.beq a b := by
  cases hB : MirTy.beq a b with
  | false => rfl
  | true =>
    exact absurd
      (congrArg (fun t => (mirTyToHead t).tag) (MirTy.beq_iff.mp hB))
      (Nat.ne_of_beq_eq_false hT)

/-- Unconditional soundness of `mirTyEqExact` against `MirTy.beq`. -/
theorem mirTyEqExact_eq :
    ∀ (fuel : Nat) (a b : MirTy) (r : Bool),
      mirTyEqExact fuel a b = some r → r = MirTy.beq a b := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b r h
    change mirTyEqExact Nat.zero a b = some r at h
    dsimp only [mirTyEqExact] at h
    -- Different tags are settled once here. The case splits below then refute
    -- every off-diagonal pair by `hT`, without evaluating the comparison.
    cases hT : Nat.beq (mirTyToHead a).tag (mirTyToHead b).tag with
    | false => rw [hT] at h; cases h; exact mirTy_beq_of_tag_ne hT
    | true =>
      rw [hT] at h
      cases a <;> first
        | (cases h <;> rfl)
        | (cases b <;> first
            | exact Bool.noConfusion hT
            | (cases h; rfl)
            | (cases h; dsimp only [MirTy.beq, mirTyToHead]
               first
                 | rw [intWidthBeqComp_eq, boolBeqComp_eq]
                 | rw [enumTyBeqComp_eq]))
  | succ fuel ih =>
    intro a b r h
    change mirTyEqExact (Nat.succ fuel) a b = some r at h
    dsimp only [mirTyEqExact] at h
    cases hT : Nat.beq (mirTyToHead a).tag (mirTyToHead b).tag with
    | false => rw [hT] at h; cases h; exact mirTy_beq_of_tag_ne hT
    | true =>
      rw [hT] at h
      cases a with
      | bool | unit | never | char | ordering | str | recSelf _ | dynTrait _
      | dynMetadata _ | fmtFormatter | opaqueBoxedError | opaquePanicLocation | fnDef _ | fnPtr _ | unsupported =>
        cases b <;> first | exact Bool.noConfusion hT | (cases h; rfl)
      | int w1 s1 =>
        cases b with
        | int w2 s2 =>
          change some (intWidthBeqComp w1 w2 && boolBeqComp s1 s2) = some r at h
          cases h; dsimp only [MirTy.beq]; rw [intWidthBeqComp_eq, boolBeqComp_eq]
        | _ => cases hT
      | enum e1 =>
        cases b with
        | enum e2 =>
          change some (enumTyBeqComp e1 e2) = some r at h
          cases h; dsimp only [MirTy.beq]; rw [enumTyBeqComp_eq]
        | _ => cases hT
      | tuple ps1 =>
        cases b with
        | tuple ps2 =>
          exact mirTyListEqExact_eq (mirTyEqExact fuel) ih
            ps1 ps2 r h
        | _ => cases hT
      | ref m1 p1 =>
        cases b with
        | ref m2 p2 =>
          change (if mutabilityBeqComp m1 m2 then mirTyEqExact fuel p1 p2
            else some false) = some r at h
          dsimp only [MirTy.beq]
          rw [← mutabilityBeqComp_eq m1 m2]
          cases hm : mutabilityBeqComp m1 m2 with
          | false => rw [hm] at h; cases h; rfl
          | true => rw [hm] at h; exact ih p1 p2 r h
        | _ => cases hT
      | rawPtr m1 p1 =>
        cases b with
        | rawPtr m2 p2 =>
          change (if mutabilityBeqComp m1 m2 then mirTyEqExact fuel p1 p2
            else some false) = some r at h
          dsimp only [MirTy.beq]
          rw [← mutabilityBeqComp_eq m1 m2]
          cases hm : mutabilityBeqComp m1 m2 with
          | false => rw [hm] at h; cases h; rfl
          | true => rw [hm] at h; exact ih p1 p2 r h
        | _ => cases hT
      | slice e1 =>
        cases b with
        | slice e2 => exact ih e1 e2 r h
        | _ => cases hT
      | rangeTo e1 =>
        cases b with
        | rangeTo e2 => exact ih e1 e2 r h
        | _ => cases hT
      | rangeFrom e1 =>
        cases b with
        | rangeFrom e2 => exact ih e1 e2 r h
        | _ => cases hT
      | range e1 =>
        cases b with
        | range e2 => exact ih e1 e2 r h
        | _ => cases hT
      | option e1 =>
        cases b with
        | option e2 => exact ih e1 e2 r h
        | _ => cases hT
      | vec e1 =>
        cases b with
        | vec e2 => exact ih e1 e2 r h
        | _ => cases hT
      | box e1 =>
        cases b with
        | box e2 => exact ih e1 e2 r h
        | _ => cases hT
      | opaqueHandle l1 =>
        cases b with
        | opaqueHandle l2 =>
          change (if structLayoutBeqComp l1 l2 then some true else some false) =
            some r at h
          change r = StructLayout.beq l1 l2
          rw [← structLayoutBeqComp_eq l1 l2]
          cases hl : structLayoutBeqComp l1 l2 <;> rw [hl] at h <;> cases h <;> rfl
        | _ => cases hT
      | struct_ l1 fs1 =>
        cases b with
        | struct_ l2 fs2 =>
          change (if structLayoutBeqComp l1 l2 then
            mirTyListEqExact (mirTyEqExact fuel) fs1 fs2
            else some false) = some r at h
          dsimp only [MirTy.beq]
          rw [← structLayoutBeqComp_eq l1 l2]
          cases hl : structLayoutBeqComp l1 l2 with
          | false => rw [hl] at h; cases h; rfl
          | true =>
            rw [hl] at h
            exact mirTyListEqExact_eq (mirTyEqExact fuel)
              ih fs1 fs2 r h
        | _ => cases hT
      | recAdt i1 d1 =>
        cases b with
        | recAdt i2 d2 =>
          change (if Nat.beq i1 i2 then mirTyEqExact fuel d1 d2
            else some false) = some r at h
          dsimp only [MirTy.beq]
          cases hi : Nat.beq i1 i2 with
          | false => rw [hi] at h; cases h; rfl
          | true => rw [hi] at h; exact ih d1 d2 r h
        | _ => cases hT
      | array _ _ | adtEnum _ _ | nonZero _ _ | float _ | simd _ _ _
      | union_ _ _ | unsafeCell _ | atomic _ => cases h

/-- Kernel-reducible `checkVal` mirror returning `none` only if `ty`
nesting exceeds `fuel`. -/
@[expose] noncomputable def symCheckVal (fuel : Nat) (v : Val) (ty : MirTy) : Option Bool :=
  match valTy?Comp v with
  | some vTy => mirTyEqExact fuel vTy ty
  | none => some false

/-- Unconditional soundness of `symCheckVal` against `checkVal`. -/
theorem symCheckVal_eq {fuel : Nat} {v : Val} {ty : MirTy} {r : Bool}
    (h : symCheckVal fuel v ty = some r) : r = checkVal v ty := by
  unfold symCheckVal at h
  unfold checkVal
  rw [← valTy?Comp_eq]
  cases hTy : valTy?Comp v with
  | none => rw [hTy] at h; cases h; rfl
  | some vTy =>
    rw [hTy] at h
    exact mirTyEqExact_eq fuel vTy ty r h

end Anneal.MirSymExec

end
