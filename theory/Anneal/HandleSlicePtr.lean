-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Trusted.MirSemantics

public section

namespace Anneal.HandleSlicePtr

open Trusted.MirAst Trusted.MirSemantics

/-!
# Raw Pointers to Slices with Heap Buffers (`Anneal.HandleSlicePtr`)

`isSupportedV2LocalTy` admits a `*const [T]` also for a `T` that owns a heap
buffer, such as a `Vec`, whose bytes in the model are not those of Rust. No
body may read a `T` through it. The theorems show what the admission checks make
of such a local (`tyHasHandleSlicePtrV2`): it is a temporary of which the body
reads only the length (`isFakePtrMetadataLocalV2`).

- `only_length_of_unmixed` is about `bodyMixesRefsAndRawPtrsV2`, which the
  default mode checks for every entry, callee and external function. It holds
  for the data layout of every target.
- `only_length_of_unmixed_tb` is about `bodyMixesHeapHandleAndRawPtrTb`, which
  Tree Borrows checks for them. That check exempts two forms of a whole body.
  Both fix the types of the locals, and none has such a pointer (`arc_locals`,
  `query_locals`).
- `refused_elsewhere` shows some of the types in which `isSupportedV2LocalTy`
  refuses such a pointer.
-/

private theorem or_left {a b : Bool} (h : a = true) : (a || b) = true := by
  rw [h]; rfl

private theorem or_right {a b : Bool} (h : b = true) : (a || b) = true := by
  rw [h]; cases a <;> rfl

private theorem or_cases {a b : Bool} (h : (a || b) = true) :
    a = true ∨ b = true := by
  cases a with
  | true => exact .inl rfl
  | false => exact .inr h

private theorem or_false {a b : Bool} (h : (a || b) = false) :
    a = false ∧ b = false := by
  cases a with
  | true => cases h
  | false => exact ⟨rfl, h⟩

private theorem and_cases {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a with
  | true => exact ⟨rfl, h⟩
  | false => cases h

/-! ## What the Type Implies -/

mutual
  private theorem leads_of_owns :
      ∀ ty : MirTy, tyHasHeapHandleV2 ty = true → tyHasHeapHandleTb ty = true
    | .opaqueBoxedError, _ | .opaqueHandle _, _ | .vec _, _ | .box _, _ => rfl
    | .array t _, h => leads_of_owns t h
    | .option t, h => leads_of_owns t h
    | .unsafeCell t, h => leads_of_owns t h
    | .recAdt _ t, h => leads_of_owns t h
    | .tuple fs, h => leads_of_owns_list fs h
    | .struct_ _ fs, h => leads_of_owns_list fs h
    | .union_ _ fs, h => leads_of_owns_list fs h
    | .adtEnum _ fs, h => leads_of_owns_list fs h
    | .bool, h | .int _ _, h | .nonZero _ _, h | .float _, h | .simd _ _ _, h
    | .unit, h | .never, h | .char, h | .str, h | .ordering, h | .enum _, h
    | .ref _ _, h | .rawPtr _ _, h | .slice _, h | .rangeTo _, h
    | .rangeFrom _, h | .range _, h | .atomic _, h | .recSelf _, h
    | .dynTrait _, h | .dynMetadata _, h | .unsupported, h | .fmtFormatter, h
    | .opaquePanicLocation, h | .fnDef _, h | .fnPtr _, h => by cases h

  private theorem leads_of_owns_list : ∀ ts : List MirTy,
      tyListHasHeapHandleV2 ts = true → tyListHasHeapHandleTb ts = true
    | [], h => by cases h
    | t :: ts, h => by
      cases or_cases h with
      | inl h => exact or_left (leads_of_owns t h)
      | inr h => exact or_right (leads_of_owns_list ts h)
end

mutual
  /-- A type with such a pointer has a raw pointer and leads to a heap buffer,
  as the checks see it. -/
  private theorem of_handle : ∀ ty : MirTy, tyHasHandleSlicePtrV2 ty = true →
      tyHasRawPtrV2 ty = true ∧ tyHasRawPtrTb ty = true ∧
        tyHasHeapHandleTb ty = true
    | .rawPtr _ pt, h => ⟨rfl, rfl, by
        cases pt with
        | slice t => exact leads_of_owns t h
        | _ => cases h⟩
    | .tuple fs, h => of_handle_list fs h
    | .option t, h => of_handle t h
    | .unsafeCell t, h => of_handle t h
    | .bool, h | .int _ _, h | .nonZero _ _, h | .float _, h | .simd _ _ _, h
    | .unit, h | .never, h | .char, h | .str, h | .ordering, h | .enum _, h
    | .array _ _, h | .vec _, h | .box _, h | .struct_ _ _, h | .union_ _ _, h
    | .adtEnum _ _, h | .recAdt _ _, h | .opaqueBoxedError, h
    | .opaqueHandle _, h | .ref _ _, h | .slice _, h | .rangeTo _, h
    | .rangeFrom _, h | .range _, h | .atomic _, h | .recSelf _, h
    | .dynTrait _, h | .dynMetadata _, h | .unsupported, h | .fmtFormatter, h
    | .opaquePanicLocation, h | .fnDef _, h | .fnPtr _, h => by cases h

  private theorem of_handle_list : ∀ ts : List MirTy,
      tyListHasHandleSlicePtrV2 ts = true →
      tyListHasRawPtrV2 ts = true ∧ tyListHasRawPtrTb ts = true ∧
        tyListHasHeapHandleTb ts = true
    | [], h => by cases h
    | t :: ts, h => by
      cases or_cases h with
      | inl h =>
        have ⟨a, b, c⟩ := of_handle t h
        exact ⟨or_left a, or_left b, or_left c⟩
      | inr h =>
        have ⟨a, b, c⟩ := of_handle_list ts h
        exact ⟨or_right a, or_right b, or_right c⟩
end

/-! ## The Walks over the Locals -/

private theorem list_has {ty : MirTy} (ht : tyHasHandleSlicePtrV2 ty = true) :
    ∀ {ts : List MirTy} {i : Nat},
      Trusted.MirSemantics.getElem? ts i = some ty →
      tyListHasHandleSlicePtrV2 ts = true
  | [], _, hi => by cases hi
  | _ :: _, 0, hi => by
    cases hi
    exact or_left ht
  | _ :: _, _ + 1, hi => or_right (list_has ht hi)

private theorem any_has {ty : MirTy} (ht : tyHasHeapHandleTb ty = true) :
    ∀ {ts : List MirTy} {i : Nat},
      Trusted.MirSemantics.getElem? ts i = some ty →
      ts.any tyHasHeapHandleTb = true
  | [], _, hi => by cases hi
  | _ :: _, 0, hi => by
    cases hi
    exact or_left ht
  | _ :: _, _ + 1, hi => or_right (any_has ht hi)

private theorem fake_of_loop {body : Body} {ty : MirTy}
    (ht : tyHasRawPtrV2 ty = true) :
    ∀ {ts : List MirTy} {n i : Nat},
      bodyHasRawPtrLocalLoopV2 body n ts = false →
      Trusted.MirSemantics.getElem? ts i = some ty →
      isFakePtrMetadataLocalV2 body (n + i) = true
  | [], _, _, _, hi => by cases hi
  | _ :: _, n, 0, h, hi => by
    cases hi
    have h := (or_false h).1
    rw [ht] at h
    change isFakePtrMetadataLocalV2 body n = true
    cases hf : isFakePtrMetadataLocalV2 body n with
    | true => rfl
    | false => rw [hf] at h; cases h
  | _ :: _, n, i + 1, h, hi => by
    have h := fake_of_loop ht (or_false h).2 hi
    rw [Nat.add_assoc, Nat.add_comm 1 i] at h
    exact h

private theorem fake_of_loop_tb {body : Body} {ty : MirTy}
    (ht : tyHasRawPtrTb ty = true) :
    ∀ {ts : List MirTy} {n i : Nat},
      bodyHasRawPtrLocalLoopTb body n ts = false →
      Trusted.MirSemantics.getElem? ts i = some ty →
      isFakePtrMetadataLocalV2 body (n + i) = true
  | [], _, _, _, hi => by cases hi
  | _ :: _, n, 0, h, hi => by
    cases hi
    have h := (or_false h).1
    rw [ht] at h
    change isFakePtrMetadataLocalV2 body n = true
    cases hf : isFakePtrMetadataLocalV2 body n with
    | true => rfl
    | false => rw [hf] at h; cases h
  | _ :: _, n, i + 1, h, hi => by
    have h := fake_of_loop_tb ht (or_false h).2 hi
    rw [Nat.add_assoc, Nat.add_comm 1 i] at h
    exact h

/-! ## The Two Exempted Forms -/

private theorem ref_of_beq {t u : MirTy} {m : Mutability}
    (h : MirTy.beq t (.ref m u) = true) : tyHasHandleSlicePtrV2 t = false := by
  cases t <;> first | rfl | cases h

private theorem arc_first {t : MirTy} {ts : List MirTy}
    (h : tbArcCopyLocals (t :: ts) = true) : t = .vec (.int .i8 false) := by
  cases t with
  | vec e => cases e with
    | int w s => cases w with
      | i8 => cases s with
        | false => rfl
        | true => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

private theorem arc_second {t : MirTy} {ts : List MirTy}
    (h : tbArcCopyLocals (.vec (.int .i8 false) :: t :: ts) = true) :
    ∃ l page rest, t = .ref .shared (.struct_ l (page :: rest)) := by
  cases t with
  | ref m pt => cases m with
    | shared => cases pt with
      | struct_ l fs => cases fs with
        | cons page rest => exact ⟨l, page, rest, rfl⟩
        | nil => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

section Forms

variable {l : StructLayout} {page : MirTy} {rest ts : List MirTy}
  {a b c d t : MirTy}

/-- The locals of the first form, from the third on. -/
private noncomputable abbrev arcFrom (l : StructLayout) (page : MirTy)
    (rest ts : List MirTy) : Bool :=
  tbArcCopyLocals
    (.vec (.int .i8 false) :: .ref .shared (.struct_ l (page :: rest)) :: ts)

private theorem arc_seventh
    (h : arcFrom l page rest (a :: b :: c :: d :: t :: ts) = true) :
    ∃ recv, t = .ref .shared recv := by
  cases t with
  | ref m recv => cases m with
    | shared => exact ⟨recv, rfl⟩
    | _ => cases h
  | _ => cases h

private theorem arc_eighth {recv : MirTy}
    (h : arcFrom l page rest
      (a :: b :: c :: d :: .ref .shared recv :: t :: ts) = true) :
    t = .range (.int .isize false) := by
  cases t with
  | range e => cases e with
    | int w s => cases w with
      | isize => cases s with
        | false => rfl
        | true => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

private theorem arc_ninth {recv : MirTy}
    (h : arcFrom l page rest (a :: b :: c :: d :: .ref .shared recv ::
      .range (.int .isize false) :: t :: ts) = true) :
    t = .ref .shared (.range (.int .isize false)) := by
  cases t with
  | ref m pt => cases m with
    | shared => cases pt with
      | range e => cases e with
        | int w s => cases w with
          | isize => cases s with
            | false => rfl
            | true => cases h
          | _ => cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

private theorem arc_slices {recv : MirTy}
    (h : arcFrom l page rest [a, b, c, d, .ref .shared recv,
      .range (.int .isize false), .ref .shared (.range (.int .isize false))] =
      true) : tyListHasHandleSlicePtrV2 [a, b, c, d] = false := by
  cases page with
  | struct_ l' fs => cases fs with
    | cons slot siblings =>
      have ⟨ha, h⟩ := and_cases (and_cases h).2
      have ⟨hb, h⟩ := and_cases h
      have ⟨hc, h⟩ := and_cases h
      have hd := (and_cases h).1
      change (tyHasHandleSlicePtrV2 a || (tyHasHandleSlicePtrV2 b ||
        (tyHasHandleSlicePtrV2 c ||
          (tyHasHandleSlicePtrV2 d || false)))) = false
      rw [ref_of_beq ha, ref_of_beq hb, ref_of_beq hc, ref_of_beq hd]
      rfl
    | nil => cases h
  | _ => cases h

/-- No local of the first form has such a pointer. -/
private theorem arc_locals : ∀ {ts : List MirTy}, tbArcCopyLocals ts = true →
    tyListHasHandleSlicePtrV2 ts = false
  | [], h => by cases h
  | [t], h => by have e := arc_first h; subst e; cases h
  | t :: u :: ts, h => by
    have e := arc_first h
    subst e
    have ⟨l, page, rest, e⟩ := arc_second h
    subst e
    cases ts with
    | nil => cases h
    | cons a ts => cases ts with
    | nil => cases h
    | cons b ts => cases ts with
    | nil => cases h
    | cons c ts => cases ts with
    | nil => cases h
    | cons d ts => cases ts with
    | nil => cases h
    | cons t ts =>
      have ⟨recv, e⟩ := arc_seventh h
      subst e
      cases ts with
      | nil => cases h
      | cons t ts =>
        have e := arc_eighth h
        subst e
        cases ts with
        | nil => cases h
        | cons t ts =>
          have e := arc_ninth h
          subst e
          cases ts with
          | cons _ _ => cases h
          | nil =>
            have h := arc_slices h
            change tyListHasHandleSlicePtrV2 [a, b, c, d] = false
            exact h

private theorem query_first {t : MirTy} {ts : List MirTy}
    (h : tbBoundQueryTypes (t :: ts) = true) : t = .bool := by
  cases t <;> first | rfl | cases h

private theorem query_second {t : MirTy} {ts : List MirTy}
    (h : tbBoundQueryTypes (.bool :: t :: ts) = true) :
    ∃ l fs, t = .ref .shared (.struct_ l fs) := by
  cases t with
  | ref m pt => cases m with
    | shared => cases pt with
      | struct_ l fs => exact ⟨l, fs, rfl⟩
      | _ => cases h
    | _ => cases h
  | _ => cases h

variable {fs : List MirTy}

private theorem query_fourth
    (h : tbBoundQueryTypes (.bool :: .ref .shared (.struct_ l fs) :: a :: t ::
      ts) = true) : ∃ ety, t = .enum ety := by
  cases t with
  | enum ety => exact ⟨ety, rfl⟩
  | _ => cases h

private theorem query_third {ety : EnumTy}
    (h : tbBoundQueryTypes (.bool :: .ref .shared (.struct_ l fs) :: t ::
      .enum ety :: ts) = true) :
    ∃ l₁ l₂ slot siblings parts, t =
      .ref .shared (.struct_ l₁ (.struct_ l₂ (slot :: siblings) :: parts)) := by
  cases t with
  | ref m pt => cases m with
    | shared => cases pt with
      | struct_ l₁ fs => cases fs with
        | cons f parts => cases f with
          | struct_ l₂ fs => cases fs with
            | cons slot siblings => exact ⟨l₁, l₂, slot, siblings, parts, rfl⟩
            | nil => cases h
          | _ => cases h
        | nil => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

/-- A type that the second form admits from the fifth local on. -/
private theorem query_other
    (h : (match t with
      | .bool | .int _ _ | .ordering | .unit => true
      | .ref .shared inner =>
        MirTy.beq t a || tbBoundOwner inner || isBorrowedKey t
      | _ => isBorrowedBound t) = true) : tyHasHandleSlicePtrV2 t = false := by
  cases t <;> first | rfl | cases h

private theorem query_rest : ∀ {ts : List MirTy},
    ts.all (fun t => match t with
      | .bool | .int _ _ | .ordering | .unit => true
      | .ref .shared inner =>
        MirTy.beq t a || tbBoundOwner inner || isBorrowedKey t
      | _ => isBorrowedBound t) = true → tyListHasHandleSlicePtrV2 ts = false
  | [], _ => rfl
  | t :: ts, h => by
    have ⟨h, hs⟩ := and_cases h
    change (tyHasHandleSlicePtrV2 t || tyListHasHandleSlicePtrV2 ts) = false
    rw [query_other h, query_rest hs]
    rfl

/-- No local of the second form has such a pointer. -/
private theorem query_locals : ∀ {ts : List MirTy},
    tbBoundQueryTypes ts = true → tyListHasHandleSlicePtrV2 ts = false
  | [], h => by cases h
  | [t], h => by have e := query_first h; subst e; cases h
  | [t, u], h => by
    have e := query_first h
    subst e
    have ⟨_, _, e⟩ := query_second h
    subst e
    cases h
  | [t, u, a], h => by
    have e := query_first h
    subst e
    have ⟨_, _, e⟩ := query_second h
    subst e
    cases h
  | t :: u :: a :: v :: ts, h => by
    have e := query_first h
    subst e
    have ⟨_, _, e⟩ := query_second h
    subst e
    have ⟨_, e⟩ := query_fourth h
    subst e
    have ⟨_, _, _, _, _, e⟩ := query_third h
    subst e
    change tyListHasHandleSlicePtrV2 ts = false
    exact query_rest (and_cases h).2

end Forms

/-! ## The Local Serves to Read a Length -/

variable {body : Body} {i : Nat} {ty : MirTy}

/-- In the default mode, a local with a raw pointer to a slice with heap buffers
serves only to read the length of the slice. -/
theorem only_length_of_unmixed [TargetLayoutProfile]
    (h : bodyMixesRefsAndRawPtrsV2 body = false)
    (hi : Trusted.MirSemantics.getElem? body.locals i = some ty)
    (ht : tyHasHandleSlicePtrV2 ty = true) :
    isFakePtrMetadataLocalV2 body i = true := by
  have h := (or_false h).1
  rw [list_has ht hi] at h
  have h := fake_of_loop (of_handle ty ht).1 h hi
  rw [Nat.zero_add] at h
  exact h

/-- Under Tree Borrows, too. -/
theorem only_length_of_unmixed_tb
    (h : bodyMixesHeapHandleAndRawPtrTb body = false)
    (hi : Trusted.MirSemantics.getElem? body.locals i = some ty)
    (ht : tyHasHandleSlicePtrV2 ty = true) :
    isFakePtrMetadataLocalV2 body i = true := by
  have ⟨_, hp, hh⟩ := of_handle ty ht
  unfold bodyMixesHeapHandleAndRawPtrTb at h
  rw [any_has hh hi] at h
  cases hr : bodyHasRawPtrLocalTb body with
  | false =>
    have h := fake_of_loop_tb hp hr hi
    rw [Nat.zero_add] at h
    exact h
  | true =>
    rw [hr] at h
    cases ha : tbArcCopyResult body with
    | true =>
      have none := arc_locals (and_cases (and_cases ha).1).2
      rw [list_has ht hi] at none
      cases none
    | false =>
      rw [ha] at h
      cases hq : tbBoundQuery body with
      | true =>
        have none := query_locals (and_cases (and_cases hq).1).2
        rw [list_has ht hi] at none
        cases none
      | false => rw [hq] at h; cases h

/-! ## Where No Local Has the Pointer -/

/-- `isSupportedV2LocalTy` refuses a type with such a pointer in any place where
`tyHasHandleSlicePtrV2` does not look for it. The first type is the pointer
itself, which it admits. -/
theorem refused_elsewhere :
    let vec : MirTy := .vec (.int .i8 false)
    let ptr : MirTy := .rawPtr .shared (.slice vec)
    let one : StructLayout :=
      { id := 1, size := 16, alignLog2 := 3, fieldOffsets := [0] }
    (isSupportedV2LocalTy ptr = true ∧ tyHasHandleSlicePtrV2 ptr = true) ∧
      ([.struct_ one [ptr], .union_ one [ptr], .array ptr 1, .vec ptr, .box ptr,
        .box (.slice ptr), .slice ptr, .ref .shared ptr,
        .ref .shared (.slice ptr), .rawPtr .shared ptr,
        .rawPtr .shared (.slice ptr), .range ptr, .atomic ptr,
        .recAdt 1 (.struct_ one [ptr])] : List MirTy).all
          (fun ty => !isSupportedV2LocalTy ty && !tyHasHandleSlicePtrV2 ty) =
        true :=
  ⟨⟨rfl, rfl⟩, rfl⟩

end Anneal.HandleSlicePtr
